(** Hoisting a bounds check gives the loop a fresh [[limit]] temporary.
    The pass stores the upper bound for an access of a given size before the
    loop starts. Each rewritten check reads that bound and keeps the pointer,
    rights and alignment of the original check. *)

From Stdlib Require Import String ZArith List Bool Lia Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Dominance
  Values Memory Runtime Ops Semantics Machine Transport Evidence Walk Invariant.
From Nanofil Require Doomed.
From Backend Require Import Order CheckGuard CheckHoist CheckGuardProof PizlonateSoundness.
From Backend Require CheckRenew CheckReuse CheckRenewProof HalfCheckProof
  Pizlonate PizlonateEvidenceProof PizlonateProof IrTerm Nfb.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Arguments near_offset : simpl never.
Local Arguments guard_chain : simpl never.
Local Arguments offset_interval : simpl never.
Local Arguments pointer_distance : simpl never.
Local Arguments lower_chain : simpl never.
Local Arguments guard_covers : simpl never.
Local Arguments limit_covers : simpl never.
Local Arguments hull_covered : simpl never.
Local Arguments hull_renewable : simpl never.

(** ## Limit allocation and instruction sites *)

(** Each candidate identifies a check by its block and index. A shared
    limit serves candidates with the same placement, base and access size. *)

Local Definition limit_inst u :=
  Let (ld_name u) L (Limit (ld_size u)) [Tmp (ld_base u)].

Local Definition limit_tuple u := (ld_place u, ld_base u, ld_size u).

Local Lemma allocated_limits names fuel k groups limits :
  alloc_limits names fuel k groups = Some limits ->
  NoDup (map ld_name limits) /\
  forall gd, In gd limits ->
    (nm_mem (ld_name gd) names = false /\ allowed_temp (ld_name gd) = true) /\ In (limit_tuple gd) groups.
Proof.
  revert names fuel k limits. induction groups as [|[[x b] sz] groups IH];
    intros names fuel k limits H; cbn [alloc_limits] in H.
  - injection H as <-. split; [constructor|contradiction].
  - destruct (fresh_prefixed_name _ _ _ _) as [[gn next]|] eqn:F; [|discriminate].
    destruct (alloc_limits _ _ _ _) as [gs|] eqn:Rest; [|discriminate].
    injection H as <-. destruct (IH _ _ _ _ Rest) as [N Every].
    split.
    + constructor; [|exact N]. intros J. apply in_map_iff in J as [gd [Eq J]].
      destruct (Every _ J) as [[Fresh _] _]. rewrite nm_mem_add,Eq,term_eqb_refl in Fresh. discriminate.
    + intros gd [<-|J]; cbn [ld_name limit_tuple ld_place ld_base ld_size].
      * split; [|now left]. split.
        -- eapply fresh_prefixed_name_fresh. exact F.
        -- eapply fresh_prefixed_name_allowed. exact F.
      * destruct (Every _ J) as [[Fresh Name] Inp]. rewrite nm_mem_add in Fresh.
        destruct (name_eqb (ld_name gd) gn); [discriminate|]. auto using in_cons.
Qed.

Local Definition site_candidate once defs doms outward l j ins c :=
  exists pre q hi r al p post lp olo ohi,
    ins = pre ++ Let q A (Check 0 hi r al) [p] :: post /\
    hc_label c = l /\ hc_idx c = j + Z.of_nat (length pre) /\
    In lp outward /\ hc_ih c = li_idom lp /\
    guard_base (lower_names once 65 p) once defs (li_body lp) doms (li_idom lp) =
      Some (hc_base c,olo,ohi) /\
    hc_size c = hi /\ lower_chain once 64 p (Tmp (hc_base c)) = true /\ valid_op (Limit hi) = true.

Local Lemma candidate_shift once defs doms outward l j pre ins c :
  site_candidate once defs doms outward l (j + Z.of_nat (length pre)) ins c ->
  site_candidate once defs doms outward l j (pre ++ ins) c.
Proof.
  intros (u & q & hi & r & al & p & post & lp & lo & hi' & -> & L & J & K).
  exists (pre ++ u),q,hi,r,al,p,post,lp,lo,hi'. rewrite app_assoc,length_app.
  repeat split; try tauto; lia.
Qed.


Local Lemma candidates_spec once defs doms outward l :
  forall ins j c, In c (hoist_candidates_insts once defs doms outward l j ins) ->
  site_candidate once defs doms outward l j ins c.
Proof.
  fix IH 1. intros [|i ins] j c J; [contradiction|].
  cbn [hoist_candidates_insts] in J.
  assert (Skip : In c (hoist_candidates_insts once defs doms outward l (j+1) ins) ->
     site_candidate once defs doms outward l j (i::ins) c).
  { intro K. apply (candidate_shift _ _ _ _ _ _ [i]). now apply IH. }
  destruct i as [q cls op args| | | | | | | | | |]; try (apply Skip; exact J).
  destruct cls; try (apply Skip; exact J). destruct op; try (apply Skip; exact J).
  destruct lo; try (apply Skip; exact J). destruct args as [|p [|a args]]; try (apply Skip; exact J).
  destruct ins as [|acc tail]; [contradiction|].
  destruct (_ && CheckRenew.renewable_access acc q) eqn:Ok; [|now apply Skip].
  destruct (first_some _ outward) as [[ih base]|] eqn:Found; [|now apply Skip].
  destruct J as [<-|J].
  - apply HalfCheckProof.first_some_spec in Found as [lp [Lp Found]].
    destruct (guard_base _ _ _ _ _ _) as [[[b lo] hi']|] eqn:B; [|discriminate].
    destruct (lower_chain once 64 p (Tmp b)) eqn:Chain; [|discriminate].
    injection Found as <- <-. apply andb_true_iff in Ok as [Size _].
    exists [],q,hi,r,align,p,(acc::tail),lp,lo,hi'.
    cbn [hc_idx hc_label hc_ih hc_base hc_size app length]. rewrite Z.add_0_r.
    repeat split; assumption || reflexivity.
  - apply (candidate_shift _ _ _ _ _ _ [Let q A (Check 0 hi r align) [p];acc]). now apply IH.
Qed.

Local Definition cand_req c := mkPlaceReq (hc_base c) (TInt (hc_size c)) (hc_ih c).
Local Definition cand_place (places : nmap name) c :=
  nm_find (place_key (hc_base c) (TInt (hc_size c)) (hc_ih c)) places.

Local Definition limits_for limits l := filter (fun gd => name_eqb (ld_place gd) l) limits.

Local Definition rewritten_block sites limits b :=
  mkBlock (b_label b) (b_phis b)
    (limited_insts sites (b_label b) 0 (b_insts b) ++
     map limit_inst (limits_for limits (b_label b))) (b_jump b).

Local Lemma rewrite_append sites l j ins extras :
  limited_insts sites l j (ins ++ map limit_inst extras) =
  limited_insts sites l j ins ++ map limit_inst extras.
Proof.
  revert j. induction ins as [|i ins IH]; intros j; cbn [limited_insts app].
  - revert j. induction extras as [|gd extras IH]; intros j; [reflexivity|].
    cbn [map limited_insts]. destruct (nm_find _ sites); cbn [limit_inst]; f_equal; apply IH.
  - now rewrite IH.
Qed.

Local Definition append_each limits b := mkBlock (b_label b) (b_phis b)
  (b_insts b ++ map limit_inst (limits_for limits (b_label b))) (b_jump b).

Local Lemma append_one gd bs : NoDup (map b_label bs) ->
  append_limit_blocks gd bs = map (append_each [gd]) bs.
Proof.
  intro N. induction bs as [|b bs IH]; [reflexivity|]. inversion N as [|? ? NotIn Tail].
  cbn [append_limit_blocks map]. destruct (name_eqb (b_label b) (ld_place gd)) eqn:E.
  - apply term_eqb_eq in E. unfold append_each at 1; unfold limits_for; cbn [filter]. rewrite <- E,term_eqb_refl.
    f_equal. symmetry. apply CheckGuardProof.map_id_ext. intros c J. unfold append_each,limits_for.
    cbn [filter]. destruct (name_eqb (ld_place gd) (b_label c)) eqn:C.
    + apply term_eqb_eq in C. exfalso. apply NotIn. rewrite E,C. now apply in_map.
    + cbn [map]. rewrite app_nil_r. now destruct c.
  - apply name_eqb_false in E. unfold append_each at 1; unfold limits_for; cbn [filter].
    rewrite (proj2 (name_eqb_false _ _) (not_eq_sym E)). cbn [map].
    rewrite app_nil_r,IH by exact Tail. now destruct b.
Qed.

Local Lemma append_all limits bs : NoDup (map b_label bs) ->
  fold_left (fun bs gd => append_limit_blocks gd bs) limits bs = map (append_each limits) bs.
Proof.
  revert bs. induction limits as [|gd limits IH]; intros bs N; cbn [fold_left].
  - symmetry. apply CheckGuardProof.map_id_ext. intros [l ph ins j] _. unfold append_each,limits_for.
    cbn. now rewrite app_nil_r.
  - rewrite append_one by exact N. rewrite IH by (rewrite map_map; exact N).
    rewrite map_map. apply map_ext. intros b. unfold append_each,limits_for.
    cbn [b_label b_phis b_insts b_jump filter]. destruct (name_eqb (ld_place gd) (b_label b));
      cbn [map]; now rewrite <- app_assoc.
Qed.

Local Lemma rewrite_blocks sites limits bs : NoDup (map b_label bs) ->
  map (fun b => mkBlock (b_label b) (b_phis b) (limited_insts sites (b_label b) 0 (b_insts b)) (b_jump b))
      (fold_left (fun bs gd => append_limit_blocks gd bs) limits bs) =
  map (rewritten_block sites limits) bs.
Proof.
  intro N. rewrite append_all,map_map by exact N. apply map_ext.
  intro b. unfold append_each,rewritten_block. cbn [b_label b_phis b_insts b_jump].
  now rewrite rewrite_append.
Qed.

(** The enclosing loop supplies a strict dominator of the check. The original
    instruction supplies its access size and the chain back to its base. *)
Local Definition source_candidate f doms c :=
  exists blk pre q hi r al p post lp olo ohi,
    In blk (fn_blocks f) /\ b_insts blk = pre ++ Let q A (Check 0 hi r al) [p] :: post /\
    hc_label c = b_label blk /\ hc_idx c = Z.of_nat (length pre) /\
    hc_ih c = li_idom lp /\ dominates doms (hc_ih c) (li_header lp) = true /\
    hc_ih c <> li_header lp /\ dominates doms (li_header lp) (hc_label c) = true /\
    is_reachable doms (hc_ih c) = true /\ In (hc_ih c) (map b_label (fn_blocks f)) /\
    guard_base (lower_names (single_definitions f) 65 p) (single_definitions f)
      (build_def_blocks (fn_blocks f)) (li_body lp) doms (li_idom lp) = Some (hc_base c,olo,ohi) /\
    hc_size c = hi /\ lower_chain (single_definitions f) 64 p (Tmp (hc_base c)) = true /\ valid_op (Limit hi) = true.

Local Lemma source_candidates f g idom doms :
  no_dups (map b_label (fn_blocks f)) = true ->
  func_cfg (fn_blocks f) = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  let bl := build_block_loops (natural_loops g doms) idom in
  forall c, In c (flat_map (fun b =>
    match nm_find (b_label b) bl with
    | Some ls => hoist_candidates_insts (single_definitions_fast f) (build_def_blocks (fn_blocks f))
                     doms ls (b_label b) 0 (b_insts b)
    | None => [] end) (fn_blocks f)) -> source_candidate f doms c.
Proof.
  intros Nd G I D bl c J. apply in_flat_map in J as [blk [B J]].
  destruct (nm_find _ bl) as [ls|] eqn:L; [|contradiction].
  apply candidates_spec in J as (pre & q & hi & r & al & p & post & lp & olo & ohi &
    Ins & Label & Idx & Lp & Header & Base & Size & Chain & Fit).
  destruct (build_block_loops_dominance _ _ _ _ _ _ _ Nd G I D L Lp) as
    (_ & Dh & Ne & Dl & Rh & Lab).
  exists blk,pre,q,hi,r,al,p,post,lp,olo,ohi. rewrite single_definitions_fast_eq in Base,Chain.
  rewrite Label,Header in *. repeat split; auto.
Qed.

Local Definition placed_candidate f doms c x :=
  source_candidate f doms c /\ is_reachable doms x = true /\
  In x (map b_label (fn_blocks f)) /\ dominates doms x (hc_ih c) = true /\
  (forall dl, nm_find (hc_base c) (build_def_blocks (fn_blocks f)) = Some dl ->
     dominates doms dl x = true).

(** The guard placement proof also applies when the request groups checks by
    access size. It gives each limit a block where its base is available. *)
Local Lemma place_candidates f g idom doms loop_of cs :
  func_cfg (fn_blocks f) = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  (forall c, In c cs -> source_candidate f doms c) ->
  let places := guard_places (cfg_entry g) (S (length (cfg_rpo g))) (build_def_blocks (fn_blocks f))
                             loop_of idom doms (map cand_req cs) in
  forall c x, In c cs -> cand_place places c = Some x -> placed_candidate f doms c x.
Proof.
  intros G I D Src places c x J Find. split; [now apply Src|].
  refine (proj2 (guard_places_sound _ _ _ _ _ _ _ _ _ _ _ G I D _ Find)).
  Unshelve. intros req K. apply in_map_iff in K as [v [<- K]].
  destruct (Src _ K) as (blk & pre & q & hi & r & al & p & post & lp & lo & hi' &
    B & Ins & Label & Idx & Header & Dh & Ne & Dl & Rh & Lab & Base & Bounds).
  cbn [cand_req pr_ih pr_base]. split; [exact Rh|]. split; [exact Lab|]. intros dl F.
  apply guard_base_spec in Base as [_ [[Param|[d [Def [_ Dom]]]] _]].
  - rewrite (CheckGuardProof.once_param_no_block _ _ Param) in F. discriminate.
  - rewrite F in Def. injection Def as <-. now rewrite Header.
Qed.

Local Definition assigned c gd :=
  ld_base gd = hc_base c /\ ld_size gd = hc_size c.

Local Definition plan_for f doms sites limits :=
  NoDup (map ld_name limits) /\
  (forall gd, In gd limits ->
    (nm_mem (ld_name gd) (all_func_names_set f) = false /\ allowed_temp (ld_name gd) = true) /\
    valid_op (Limit (ld_size gd)) = true /\
    exists c, ld_base gd = hc_base c /\ placed_candidate f doms c (ld_place gd)) /\
  (forall l j gn, nm_find (CheckRenew.site_key l j) sites = Some gn ->
    exists c gd, hc_label c = l /\ hc_idx c = j /\ In gd limits /\ ld_name gd = gn /\
      assigned c gd /\ placed_candidate f doms c (ld_place gd)).

Local Definition site_step places limits (m : nmap name) c :=
  match cand_place places c with
  | Some x =>
    match first_some (fun gd =>
      if name_eqb (ld_place gd) x && name_eqb (ld_base gd) (hc_base c)
         && (ld_size gd =? hc_size c)
      then Some (ld_name gd) else None) limits with
    | Some gn => nm_add (CheckRenew.site_key (hc_label c) (hc_idx c)) gn m
    | None => m end
  | None => m end.

Local Lemma sites_origin cs places limits l j gn :
  nm_find (CheckRenew.site_key l j) (fold_left (site_step places limits) cs nm_empty) = Some gn ->
  exists c gd, In c cs /\ hc_label c = l /\ hc_idx c = j /\ In gd limits /\ ld_name gd = gn /\
    assigned c gd /\ cand_place places c = Some (ld_place gd).
Proof.
  set (good := fun m => forall l j gn, nm_find (CheckRenew.site_key l j) m = Some gn ->
    exists c gd, In c cs /\ hc_label c = l /\ hc_idx c = j /\ In gd limits /\ ld_name gd = gn /\
    assigned c gd /\ cand_place places c = Some (ld_place gd)).
  apply (fun H : good _ => H l j gn). apply CheckGuardProof.fold_keeps;
    [|intros i y n F; rewrite nm_find_empty in F; discriminate].
  intros c m J Good. unfold site_step. destruct (cand_place places c) as [x|] eqn:Place; [|exact Good].
  destruct (first_some _ limits) as [n|] eqn:Find; [|exact Good]. intros l' j' gn' F.
  rewrite nm_find_add in F. destruct (name_eqb _ _) eqn:Eq; [|now apply Good].
  apply term_eqb_eq in Eq. injection Eq as -> ->. injection F as <-.
  apply HalfCheckProof.first_some_spec in Find as [gd [Gd Find]].
  destruct (andb _ _) eqn:OK; [|discriminate]. injection Find as <-.
  repeat rewrite andb_true_iff in OK. destruct OK as [[Pl Ba] Size].
  apply term_eqb_eq in Pl,Ba. apply Z.eqb_eq in Size.
  exists c,gd. unfold assigned. rewrite Pl. auto 12.
Qed.

Local Lemma function_plan f :
  hoist_checks_func f = f \/ exists doms sites limits,
    block_intervals (fn_blocks f) = Some doms /\ no_dups (map b_label (fn_blocks f)) = true /\
    setjmp_func f = false /\ plan_for f doms sites limits /\
    hoist_checks_func f = CheckGuardProof.with_blocks f (map (rewritten_block sites limits) (fn_blocks f)).
Proof.
  unfold hoist_checks_func. destruct (setjmp_func f || negb _) eqn:Skip; [auto|].
  apply orb_false_iff in Skip as [Sj Nd]. apply negb_false_iff in Nd.
  destruct (func_cfg _) as [g|] eqn:G; [|auto]. destruct (cfg_idoms g) as [idom|] eqn:I; [|auto].
  destruct (dom_intervals g idom) as [doms|] eqn:D; [|auto].
  remember (natural_loops g doms) as loops eqn:L. destruct loops as [|hd tl]; [auto|].
  pose proof (source_candidates f g idom doms Nd G I D) as Src. rewrite <- L in Src.
  cbv zeta in Src. match type of Src with forall c, In c ?cs -> _ =>
    remember cs as candidates eqn:Cs in Src |- * end.
  destruct candidates as [|c tail]; [auto|].
  set (cs := c :: tail) in Src |- *.
  set (loops := hd :: tl).
  set (places := guard_places (cfg_entry g) (S (length (cfg_rpo g)))
    (build_def_blocks (fn_blocks f)) (build_loop_of (fn_blocks f) (build_block_loops loops idom))
    idom doms (map cand_req cs)).
  assert (Placed := place_candidates _ _ _ _ (build_loop_of (fn_blocks f) (build_block_loops loops idom))
                     cs G I D Src).
  change (forall a x, In a cs -> cand_place places a = Some x -> placed_candidate f doms a x) in Placed.
  match goal with |- context [alloc_limits ?names ?fuel ?k ?groups] =>
    destruct (alloc_limits names fuel k groups) as [limits|] eqn:Alloc end; [|auto].
  right. exists doms,(fold_left (site_step places limits) cs nm_empty),limits.
  split; [unfold block_intervals; now rewrite G,I|]. split; [exact Nd|]. split; [exact Sj|].
  split; [|unfold CheckGuardProof.with_blocks; f_equal; apply rewrite_blocks; now apply PizlonateProof.nodup_names].
  destruct (allocated_limits _ _ _ _ _ Alloc) as [N Every]. split; [exact N|]. split.
  - intros gd J. destruct (Every _ J) as [Fresh Member]. split; [exact Fresh|].
    apply CheckGuardProof.sort_members,in_flat_map in Member as [a [C Member]].
    change (In (limit_tuple gd) (match cand_place places a with
      | Some x => [(x,hc_base a,hc_size a)] | None => [] end)) in Member.
    destruct (cand_place places a) as [x|] eqn:Place; [|contradiction].
    destruct Member as [Eq|[]]. unfold limit_tuple in Eq. injection Eq as X B Sz.
    destruct (Src _ C) as (blk & pre & q & hi & r & al & p & post & lp & olo & ohi &
      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Size & _ & Fit).
    split; [now rewrite <- Sz,Size|]. exists a. split; [congruence|apply Placed; congruence].
  - intros l j gn F. apply sites_origin in F as (a & gd & C & Lab & Idx & J & Name & A0 & P0).
    exists a,gd. auto 8.
Qed.

(** ## Executable refinement *)

(** The refinement checker collects the new names in block order. Each
    limit belongs to one block, so this traversal collects a permutation
    of the names in allocation order. *)

Local Lemma gather_limits limits bs :
  NoDup (map b_label bs) ->
  (forall gd, In gd limits -> In (ld_place gd) (map b_label bs)) ->
  Permutation (flat_map (fun b => limits_for limits (b_label b)) bs) limits.
Proof.
  intros N Loc. induction limits as [|gd gs IH].
  - induction bs as [|b bs IH]; [constructor|]. cbn [flat_map limits_for filter app].
    apply IH; [now inversion N|contradiction].
  - specialize (IH (fun d J => Loc d (or_intror J))).
    eapply Permutation_trans; [|apply perm_skip,IH].
    specialize (Loc gd (or_introl eq_refl)). clear IH.
    induction bs as [|b bs IH]; [contradiction|]. inversion N as [|? ? NotIn Tail].
    cbn [flat_map]. unfold limits_for at 1. cbn [filter].
    destruct (name_eqb (ld_place gd) (b_label b)) eqn:Eq.
    + apply term_eqb_eq in Eq. apply perm_skip. apply Permutation_app_head.
      assert (Same : flat_map (fun b => limits_for (gd::gs) (b_label b)) bs =
                     flat_map (fun b => limits_for gs (b_label b)) bs).
      { apply CheckGuardProof.flat_map_ext_in. intros a J. unfold limits_for. cbn [filter].
        destruct (name_eqb (ld_place gd) (b_label a)) eqn:F; [|reflexivity].
        apply term_eqb_eq in F. exfalso. apply NotIn. rewrite <- Eq,F. now apply in_map. }
      rewrite Same. reflexivity.
    + eapply Permutation_trans; [apply Permutation_app_head,IH; [exact Tail|]|symmetry; apply Permutation_middle].
      destruct Loc as [E|Loc]; [subst; rewrite <- E,term_eqb_refl in Eq; discriminate|exact Loc].
Qed.

Local Definition edit_inst sites l j i :=
  match nm_find (CheckRenew.site_key l j) sites, i with
  | Some gn, Let q A (Check lo hi r al) [p] => Let q A (CheckLimit lo hi r al) [p;Tmp gn]
  | _, _ => i end.

Local Lemma edit_cases sites l j i :
  edit_inst sites l j i = i \/
  exists q lo hi r al p gn, i = Let q A (Check lo hi r al) [p] /\
    nm_find (CheckRenew.site_key l j) sites = Some gn /\
    edit_inst sites l j i = Let q A (CheckLimit lo hi r al) [p;Tmp gn].
Proof.
  unfold edit_inst. destruct (nm_find _ _) as [gn|] eqn:F; [|auto].
  destruct i as [q k o args| | | | | | | | | |]; try (now left).
  destruct k; try (now left). destruct o; try (now left).
  destruct args as [|p [|]]; try (now left). right; eauto 10.
Qed.

Local Lemma block_refined sites limits b :
  hoist_refines_block_b b (rewritten_block sites limits b) =
  Some (map ld_name (limits_for limits (b_label b))).
Proof.
  unfold hoist_refines_block_b,rewritten_block. cbn [b_label b_phis b_jump b_insts].
  rewrite !term_eqb_refl,(HalfCheckProof.forall2b_refl _ (fun x => term_eqb_refl (IrTerm.enc_phi x))).
  cbn [andb negb]. set (ds := limits_for limits (b_label b)).
  assert (Len : forall ins j, length (limited_insts sites (b_label b) j ins) = length ins).
  { induction ins; cbn [limited_insts length]; auto. }
  rewrite <- (Len (b_insts b) 0) at 1. rewrite CheckGuardProof.split_prefix.
  assert (Ref : forall ins j, CheckReuse.forall2b hoist_refines_inst_b ins (limited_insts sites (b_label b) j ins) = true).
  { induction ins as [|i ins IH]; intro j; [reflexivity|].
    change (hoist_refines_inst_b i (edit_inst sites (b_label b) j i) && CheckReuse.forall2b hoist_refines_inst_b ins (limited_insts sites (b_label b) (j+1) ins) = true).
    rewrite IH,andb_true_r. destruct (edit_cases sites (b_label b) j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)].
    - unfold hoist_refines_inst_b. now rewrite term_eqb_refl.
    - unfold hoist_refines_inst_b. apply orb_true_iff; right. rewrite !term_eqb_refl,!Z.eqb_refl.
      destruct r,p; cbn; rewrite ?term_eqb_refl,?Z.eqb_refl; reflexivity. }
  rewrite Ref. induction ds as [|gd ds IH]; [reflexivity|].
  cbn [map limit_inst trailing_limits]. now rewrite IH.
Qed.

Local Lemma reads_refined sites l gset ins j extra :
  (forall j gn, nm_find (CheckRenew.site_key l j) sites = Some gn -> nm_mem gn gset = true) ->
  limit_reads_ok_insts gset ins (limited_insts sites l j ins ++ extra) = true.
Proof.
  intro All. revert j. induction ins as [|i ins IH]; intro j; [reflexivity|].
  change (limit_reads_ok_insts gset (i::ins) (edit_inst sites l j i :: (limited_insts sites l (j+1) ins ++ extra)) = true).
  cbn [limit_reads_ok_insts]. rewrite IH,andb_true_r.
  destruct (edit_cases sites l j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)].
  - destruct i as [q k o args| | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. destruct o; reflexivity.
  - exact (All j gn F).
Qed.

Local Lemma refinement_by_blocks f sites limits :
  NoDup (map ld_name limits) ->
  Permutation (flat_map (fun b => limits_for limits (b_label b)) (fn_blocks f)) limits ->
  (forall gd, In gd limits -> nm_mem (ld_name gd) (all_func_names_set f) = false) ->
  (forall l j gn, nm_find (CheckRenew.site_key l j) sites = Some gn -> In gn (map ld_name limits)) ->
  hoist_refines_item_b (IFunc f)
    (IFunc (CheckGuardProof.with_blocks f (map (rewritten_block sites limits) (fn_blocks f)))) = true.
Proof.
  intros N Pm Fresh Sites. unfold hoist_refines_item_b,CheckGuardProof.with_blocks.
  cbn [fn_name fn_linkage fn_params fn_ret fn_blocks].
  rewrite !term_eqb_refl,length_map,Nat.eqb_refl.
  rewrite (HalfCheckProof.forall2b_refl (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b)))
    by (intros [k n]; cbn [fst snd]; rewrite term_eqb_refl; now destruct k).
  cbn [andb negb].
  match goal with |- context [match ?collect (fn_blocks f) _ with _ => _ end] =>
    assert (C : forall bs, collect bs (map (rewritten_block sites limits) bs) =
      Some (map ld_name (flat_map (fun b => limits_for limits (b_label b)) bs))) end.
  { induction bs as [|b bs IH]; [reflexivity|]. cbn [map flat_map].
    rewrite block_refined,IH,map_app. reflexivity. }
  rewrite C. set (ns := map ld_name (flat_map _ (fn_blocks f))).
  assert (Pn : Permutation ns (map ld_name limits)) by (apply Permutation_map; exact Pm).
  rewrite (CheckGuardProof.nodup_test ns (Permutation_NoDup (Permutation_sym Pn) N)).
  apply andb_true_iff. split.
  - cbn [andb]. apply forallb_forall. intros n K. apply (Permutation_in _ Pn),in_map_iff in K as [gd [<- J]].
    now rewrite Fresh.
  - clearbody ns. clear Pm. induction (fn_blocks f) as [|b bs IH]; [reflexivity|]. cbn [map CheckReuse.forall2b].
    apply andb_true_iff. split; [|exact IH].
    apply reads_refined. intros j gn F. apply CheckGuardProof.names_fold_mem. left.
    exact (Permutation_in _ (Permutation_sym Pn) (Sites _ _ _ F)).
Qed.

Local Lemma hoist_identity f : hoist_refines_item_b (IFunc f) (IFunc f) = true.
Proof.
  assert (Empty : forall l j ins, limited_insts nm_empty l j ins = ins).
  { intros l j ins. revert j. induction ins as [|i ins IH]; intros j; [reflexivity|].
    cbn [limited_insts]. now rewrite nm_find_empty,IH. }
  assert (Eq : CheckGuardProof.with_blocks f (map (rewritten_block nm_empty []) (fn_blocks f)) = f).
  { unfold CheckGuardProof.with_blocks. rewrite CheckGuardProof.map_id_ext by
      (intros b _; unfold rewritten_block; rewrite Empty; cbn [limits_for filter map];
       rewrite app_nil_r; now destruct b). now destruct f. }
  rewrite <- Eq at 2. apply refinement_by_blocks; try constructor; try contradiction.
  - clear Eq. induction (fn_blocks f); [reflexivity|exact IHl].
  - intros l j gn F. now rewrite nm_find_empty in F.
Qed.

(** The executable refinement checker accepts the output of the hoist pass for every input module. *)
Theorem hoist_checks_refines_b : forall md,
  hoist_refines_module_b md (hoist_checks_module md) = true.
Proof.
  unfold hoist_refines_module_b,hoist_checks_module. induction md as [|it md IH]; [reflexivity|].
  cbn [map CheckReuse.forall2b]. rewrite IH,andb_true_r.
  destruct it as [f| | |]; try apply term_eqb_refl.
  cbn [hoist_checks_item]. destruct (function_plan f) as [->|(doms & sites & limits & BD & Nd & Sj & [N [Gs Ss]] & ->)].
  - apply hoist_identity.
  - apply refinement_by_blocks; [exact N| |intros gd J; exact (proj1 (proj1 (Gs gd J)))|].
    + apply gather_limits; [now apply PizlonateProof.nodup_names|]. intros gd J.
      destruct (Gs gd J) as (_ & _ & c & _ & _ & _ & Lab & _). exact Lab.
    + intros l j gn F. destruct (Ss l j gn F) as (c & gd & _ & _ & J & <- & _). now apply in_map.
Qed.

(** ## Definition tables *)

(** The validator counts definitions across the whole function. Each
    original instruction retains its destination and class, and each
    appended limit contributes one long integer definition under a fresh name. *)

Local Definition edited f sites limits :=
  CheckGuardProof.with_blocks f (map (rewritten_block sites limits) (fn_blocks f)).

Local Definition unchanged_shape i t :=
  i = t \/ exists q lo hi r al p gn, i = Let q A (Check lo hi r al) [p] /\
                                     t = Let q A (CheckLimit lo hi r al) [p;Tmp gn].

Local Lemma edit_shape sites l j i : unchanged_shape i (edit_inst sites l j i).
Proof. destruct (edit_cases sites l j i) as [->|(? & ? & ? & ? & ? & ? & ? & -> & _ & ->)];
  [now left|right; eauto 10]. Qed.

Local Lemma limited_shape sites l j ins :
  Forall2 unchanged_shape ins (limited_insts sites l j ins).
Proof.
  revert j. induction ins as [|i ins IH]; intro j; [constructor|].
  constructor; [apply edit_shape|apply IH].
Qed.

Local Definition def_shape d e := d = e \/ exists i t, d = DInst i /\ e = DInst t /\ unchanged_shape i t.
Local Definition binding_shape (a b : name * def) := fst a = fst b /\ def_shape (snd a) (snd b).

Local Lemma core_defs sites l j ins :
  Forall2 binding_shape
    (flat_map (fun i => map (fun dk => (fst dk,DInst i)) (inst_temp_defs i)) ins)
    (flat_map (fun i => map (fun dk => (fst dk,DInst i)) (inst_temp_defs i)) (limited_insts sites l j ins)).
Proof.
  induction (limited_shape sites l j ins) as [|i t xs ys Sh _ IH]; [constructor|].
  cbn [flat_map]. apply Forall2_app; [|exact IH].
  assert (Ds : inst_temp_defs i = inst_temp_defs t) by
    (destruct Sh as [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  rewrite <- Ds. clear Ds. induction (inst_temp_defs i) as [|[n k] rest K]; constructor; auto.
  split; [reflexivity|]. right. exists i,t; auto.
Qed.

Local Lemma core_binding_shape f sites :
  Forall2 binding_shape (all_defs f) (all_defs (edited f sites [])).
Proof.
  unfold all_defs,edited,CheckGuardProof.with_blocks. cbn [fn_params fn_blocks]. apply Forall2_app.
  - apply HalfCheckProof.Forall2_refl. intro x. split; [reflexivity|now left].
  - induction (fn_blocks f) as [|b bs IH]; [constructor|]. cbn [map flat_map].
    apply Forall2_app; [|exact IH]. apply Forall2_app.
    + apply HalfCheckProof.Forall2_refl. intro x. split; [reflexivity|now left].
    + unfold rewritten_block,limits_for. cbn [b_insts filter map].
      rewrite app_nil_r. apply core_defs.
Qed.

Local Lemma collect_extras {X} sites limits bs (phis : block -> list X) (ins : inst -> list X) :
  Permutation
    (flat_map (fun b => phis b ++ flat_map ins (b_insts (rewritten_block sites limits b))) bs)
    (flat_map (fun b => phis b ++ flat_map ins (b_insts (rewritten_block sites [] b))) bs ++
     flat_map (fun gd => ins (limit_inst gd))
       (flat_map (fun b => limits_for limits (b_label b)) bs)).
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [flat_map].
  unfold rewritten_block,limits_for in *. cbn [b_insts filter map] in *. rewrite !flat_map_app,CheckGuardProof.flat_after_map.
  cbn [limits_for filter flat_map map]. rewrite !app_nil_r.
  repeat rewrite <- app_assoc. apply Permutation_app_head,Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_head,IH|].
  repeat rewrite <- app_assoc. apply Permutation_app_swap_app.
Qed.

Local Lemma defs_permute f sites limits :
  Permutation (flat_map (fun b => limits_for limits (b_label b)) (fn_blocks f)) limits ->
  Permutation (all_defs (edited f sites limits))
    (all_defs (edited f sites []) ++ map (fun gd => (ld_name gd,DInst (limit_inst gd))) limits).
Proof.
  intros Pm. unfold all_defs,edited,CheckGuardProof.with_blocks. cbn [fn_params fn_blocks].
  rewrite <- app_assoc. apply Permutation_app_head. rewrite !CheckGuardProof.flat_after_map.
  eapply Permutation_trans; [apply collect_extras|].
  apply Permutation_app_head.
  replace (map (fun gd => (ld_name gd,DInst (limit_inst gd))) limits)
    with (flat_map (fun gd => map (fun dk => (fst dk,DInst (limit_inst gd))) (inst_temp_defs (limit_inst gd))) limits)
    by (clear Pm; induction limits; [reflexivity|cbn [map flat_map limit_inst inst_temp_defs fst app]; f_equal; exact IHlimits]).
  now apply Permutation_flat_map.
Qed.

Local Lemma rows_shape n xs ys : Forall2 binding_shape xs ys ->
  Forall2 def_shape (CheckReuseProof.rows n xs) (CheckReuseProof.rows n ys).
Proof.
  induction 1 as [|[a d] [b e] xs ys [Eq Sh] _ IH]; [constructor|].
  cbn [fst snd] in Eq,Sh. subst b. unfold CheckReuseProof.rows in *. cbn [filter fst].
  destruct (name_eqb n a); [constructor; assumption|exact IH].
Qed.

Inductive hoist_lookup : option def -> option def -> Prop :=
| hoist_lookup_same : forall d, hoist_lookup d d
| hoist_lookup_edit : forall q lo hi r al p gn,
    hoist_lookup (Some (DInst (Let q A (Check lo hi r al) [p])))
                 (Some (DInst (Let q A (CheckLimit lo hi r al) [p;Tmp gn])))
| hoist_lookup_new : forall gd, hoist_lookup None (Some (DInst (limit_inst gd))).

Local Lemma unique_rows_shape ds es : Forall2 def_shape ds es ->
  hoist_lookup (CheckReuseProof.only_row ds) (CheckReuseProof.only_row es).
Proof.
  destruct 1 as [|d e ds es Sh R]; [constructor|]. destruct R; [|constructor].
  destruct Sh as [->|(i & t & -> & -> & [->|(q & lo & hi & r & al & p & gn & -> & ->)])]; constructor.
Qed.

Local Lemma limit_rows {X} (get : limit_desc -> X) gs n :
  CheckReuseProof.rows n (map (fun gd => (ld_name gd,get gd)) gs) =
    map get (filter (fun gd => name_eqb n (ld_name gd)) gs).
Proof.
  unfold CheckReuseProof.rows. induction gs as [|gd gs IH]; [reflexivity|].
  cbn [map filter fst]. destruct (name_eqb n (ld_name gd)); cbn [map snd]; congruence.
Qed.

Local Lemma filter_no_limit gs n :
  ~ In n (map ld_name gs) -> filter (fun gd => name_eqb n (ld_name gd)) gs = [].
Proof.
  induction gs as [|gd gs IH]; intro H; [reflexivity|].
  cbn [filter]. destruct (name_eqb n (ld_name gd)) eqn:E.
  - apply term_eqb_eq in E. exfalso. apply H. now left.
  - apply IH; intro J; apply H; now right.
Qed.

Local Lemma filter_one_limit gs gd :
  NoDup (map ld_name gs) -> In gd gs ->
  filter (fun d => name_eqb (ld_name gd) (ld_name d)) gs = [gd].
Proof.
  induction gs as [|d gs IH]; [intros _ H; contradiction|]. intros N [<-|J];
    inversion N as [|? ? Ne Nr]; cbn [filter].
  - now rewrite term_eqb_refl,filter_no_limit.
  - destruct (name_eqb (ld_name gd) (ld_name d)) eqn:E; [|now apply IH].
    apply term_eqb_eq in E. exfalso. apply Ne. rewrite <- E. now apply in_map.
Qed.

Local Lemma plan_permutation f doms sites limits :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites limits ->
  Permutation (flat_map (fun b => limits_for limits (b_label b)) (fn_blocks f)) limits.
Proof.
  intros Nd [_ [Gs _]]. apply gather_limits; [now apply PizlonateProof.nodup_names|].
  intros gd J. destruct (Gs gd J) as (_ & _ & c & _ & _ & _ & Lab & _). exact Lab.
Qed.

Section Definitions.
Variables (f : func) (sites : nmap name) (limits : list limit_desc) (doms : nmap (Z*Z)).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites limits.
Let out := edited f sites limits.
Let generated := map (fun gd => (ld_name gd,DInst (limit_inst gd))) limits.

Local Lemma fresh_in_plan gd : In gd limits -> nm_mem (ld_name gd) (all_func_names_set f) = false.
Proof. intros J. exact (proj1 (proj1 (proj1 (proj2 Plan) gd J))). Qed.

Local Lemma lookup_parts n : lookup n (single_definitions out) =
  CheckReuseProof.only_row (CheckReuseProof.rows n (all_defs (edited f sites [])) ++
                            CheckReuseProof.rows n generated).
Proof.
  rewrite CheckReuseProof.lookup_single, <- CheckReuseProof.rows_app.
  apply CheckGuardProof.only_row_perm,CheckGuardProof.rows_perm,defs_permute. exact (plan_permutation _ _ _ _ Nd Plan).
Qed.

Local Lemma original_lookup_new gd : In gd limits ->
  lookup (ld_name gd) (single_definitions f) = None /\
  lookup (ld_name gd) (single_definitions out) = Some (DInst (limit_inst gd)).
Proof.
  intro J. pose proof (fresh_in_plan gd J) as Fresh.
  assert (Old : CheckReuseProof.rows (ld_name gd) (all_defs f) = []).
  { destruct (CheckReuseProof.rows _ _) as [|d ds] eqn:E; auto. exfalso.
    assert (In d (CheckReuseProof.rows (ld_name gd) (all_defs f))) by (rewrite E; now left).
    apply CheckGuardProof.row_member in H. now rewrite (CheckGuardProof.all_defs_names _ _ _ H) in Fresh. }
  pose proof (rows_shape (ld_name gd) _ _ (core_binding_shape f sites)) as R.
  rewrite Old in R. inversion R. rewrite lookup_parts,CheckReuseProof.lookup_single,Old.
  unfold generated. rewrite limit_rows,filter_one_limit by (exact (proj1 Plan)||exact J).
  match goal with E : [] = CheckReuseProof.rows _ _ |- _ => rewrite <- E end. auto.
Qed.

Local Lemma lookup_original n : ~ In n (map ld_name limits) ->
  hoist_lookup (lookup n (single_definitions f)) (lookup n (single_definitions out)).
Proof.
  intros N. rewrite lookup_parts,CheckReuseProof.lookup_single.
  unfold generated. rewrite limit_rows,filter_no_limit by exact N. cbn [map]. rewrite app_nil_r.
  apply unique_rows_shape,rows_shape,core_binding_shape.
Qed.

Local Lemma lookup_edits n :
  hoist_lookup (lookup n (single_definitions f)) (lookup n (single_definitions out)).
Proof.
  destruct (in_dec (fun a b => Bool.reflect_dec _ _ (iff_reflect _ _ (iff_sym (name_eqb_true a b))))
    n (map ld_name limits)) as [J|J]; [|now apply lookup_original].
  apply in_map_iff in J as [gd [<- J]]. destruct (original_lookup_new _ J) as [-> ->]. constructor.
Qed.

Local Lemma lookup_known n : nm_mem n (all_func_names_set f) = true ->
  once_has (single_definitions out) n = once_has (single_definitions f) n.
Proof.
  intro H. unfold once_has.
  assert (N : ~ In n (map ld_name limits)).
  { intros J. apply in_map_iff in J as [gd' [<- J]]. pose proof (fresh_in_plan gd' J). congruence. }
  rewrite lookup_parts. unfold generated. rewrite limit_rows,filter_no_limit by exact N.
  cbn [map]. rewrite app_nil_r.
  pose proof (rows_shape n _ _ (core_binding_shape f sites)) as R.
  rewrite CheckReuseProof.lookup_single. destruct R; [reflexivity|]. destruct R; reflexivity.
Qed.
End Definitions.

(** ## Pointer chains and bounds *)

(** The validator follows [[flight|flights]] to find the base of a checked pointer.
    Hoisting preserves each link in that chain and the pointer class of its base.
    The interval analysis also gives the same answers for the original operands. *)

Local Ltac same_term := cbv beta iota zeta; match goal with |- ?a = ?a => reflexivity end.

(** A [[flight]] that names a lower donor reads that donor as a pointer.
    Following these donors therefore preserves the pointer class at each step. *)
Local Lemma lower_typed md f fuel p b : CheckReuseProof.body_types md f ->
  valid_use (temp_defs f) P p = true -> lower_chain (single_definitions f) fuel p (Tmp b) = true ->
  valid_use (temp_defs f) P (Tmp b) = true.
Proof.
  intros V. revert p. induction fuel as [|fuel IH]; intros p T;
    intro E; unfold lower_chain in E; fold lower_chain in E; apply orb_true_iff in E as [Eq|Rest].
  all: try (apply value_eqb_eq in Eq; now subst p).
  - discriminate.
  - destruct p as [n| |]; try discriminate.
    destruct (lookup n _) as [[| |i]|] eqn:F; try discriminate.
    destruct i as [|dst o args lw| | | | | | | | |]; try discriminate.
    destruct lw as [|d]; try discriminate. exact (IH d (CheckReuseProof.query_flight _ _ V _ _ _ _ _ F) Rest).
Qed.

Section Queries.
Variables (f : func) (sites : nmap name) (limits : list limit_desc) (doms : nmap (Z*Z)).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites limits.
Let once := single_definitions f.
Let later := single_definitions (edited f sites limits).

Local Lemma oi_same fuel v k depth m : oi later fuel v k depth m = oi once fuel v k depth m.
Proof.
  revert v k depth m. induction fuel as [|fuel IH]; intros [n|c|g] k depth m;
    cbn [oi]; try reflexivity.
  destruct (memo_lookup n k m); [reflexivity|]. destruct (depth <? 32); [|reflexivity].
  pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  destruct E as [d|q lo hi r al p gn|gd].
  - destruct d as [[|ph|[dst cls o args| | | | | | | | | |]]|]; try reflexivity.
    destruct (name_eqb dst n && class_eqb cls k); [|reflexivity].
    rewrite (HalfCheckProof.op_interval_ext _ _ o args k m (fun v k m => IH v k (depth+1) m)).
    reflexivity.
  - destruct (name_eqb q n && class_eqb A k); reflexivity.
  - unfold limit_inst. destruct (name_eqb (ld_name gd) n && class_eqb L k); reflexivity.
Qed.

Local Lemma interval_same v k : offset_interval later v k = offset_interval once v k.
Proof. unfold offset_interval. now rewrite oi_same. Qed.

Local Lemma chain_same p : guard_chain later p = guard_chain once p.
Proof.
  unfold guard_chain. generalize 0 at 1 3; generalize 0; generalize 64%nat. intros fuel lo hi. revert p lo hi.
  induction fuel as [|fuel IH]; intros [n|c|g] lo hi; cbn [guard_chain_go]; try reflexivity.
  f_equal. pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  destruct E as [d| |]; try reflexivity.
  destruct d as [[|ph|[|dst o args lw| | | | | | | | |]]|]; try reflexivity.
  destruct lw as [|base]; [reflexivity|]. destruct (flight_term o args base) as [[ov sg]|]; [|reflexivity].
  rewrite interval_same. destruct (offset_interval once ov L) as [[l h]|]; [|reflexivity].
  destruct (sg =? 1); apply IH.
Qed.

Local Lemma lower_same fuel p base : lower_chain later fuel p base = lower_chain once fuel p base.
Proof.
  revert p. induction fuel as [|fuel IH]; intros [n|c|g]; unfold lower_chain; fold lower_chain;
    try reflexivity. f_equal.
  pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  destruct E as [d| |]; try reflexivity. destruct d as [[|ph|[|dst o args lw| | | | | | | | |]]|]; try reflexivity.
  destruct lw; [reflexivity|apply IH].
Qed.

Local Opaque guard_chain lower_chain offset_interval.

Local Lemma exact_same e : CheckGuardProof.known_value f (fst e) -> exact_base later e = exact_base once e.
Proof.
  intros K. destruct e as [[n| |] [a b]]; try reflexivity. unfold exact_base.
  unfold later,once. now rewrite (lookup_known _ _ _ _ Nd Plan n K).
Qed.

Local Lemma distance_same p b : CheckGuardProof.known_value f p -> pointer_distance later p b = pointer_distance once p b.
Proof.
  intro K. unfold pointer_distance. rewrite !chain_same.
  apply CheckGuardProof.first_some_ext_in. intros e J. now rewrite exact_same by (eapply CheckGuardProof.chain_known; eassumption).
Qed.

Local Opaque pointer_distance.

Local Lemma guard_same p gn lo hi : CheckGuardProof.known_value f gn ->
  guard_covers later p gn lo hi = guard_covers once p gn lo hi.
Proof.
  intros K. destruct gn as [n| |]; [|reflexivity|reflexivity]. unfold guard_covers.
  pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  pose proof (lookup_known _ _ _ _ Nd Plan n K) as Has. fold once later in Has. unfold once_has in Has.
  remember (lookup n once) as a eqn:Q in E,Has |- *.
  remember (lookup n later) as b in E,Has |- *. destruct E as [d| |]; [|reflexivity|discriminate].
  destruct d as [[|ph|[dst k o args| | | | | | | | | |]]|]; try same_term.
  destruct k; try same_term. destruct o; try same_term.
  destruct args as [|[base| |] [|]]; try same_term.
  assert (Kb : CheckGuardProof.known_value f (Tmp base)).
  { eapply CheckGuardProof.known_use; [apply CheckReuseProof.once_instruction with (n:=n); symmetry; exact Q|].
    intros z E. injection E as <-. now left. }
  rewrite chain_same. unfold later,once. now rewrite (lookup_known _ _ _ _ Nd Plan base Kb).
Qed.

Local Lemma limit_same p u lo hi : CheckGuardProof.known_value f u -> limit_covers later p u lo hi = limit_covers once p u lo hi.
Proof.
  intro K. destruct u as [n| |]; [|reflexivity|reflexivity]. unfold limit_covers.
  pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  pose proof (lookup_known _ _ _ _ Nd Plan n K) as Has. fold once later in Has. unfold once_has in Has.
  remember (lookup n once) as a eqn:Q in E,Has |- *. remember (lookup n later) as b in E,Has |- *.
  destruct E as [d| |]; [|reflexivity|discriminate].
  destruct d as [[|ph|[dst k o args| | | | | | | | | |]]|]; try same_term.
  destruct k; try same_term. destruct o; try same_term.
  destruct args as [|[base| |] [|]]; try same_term.
  assert (Kb : CheckGuardProof.known_value f (Tmp base)).
  { eapply CheckGuardProof.known_use; [apply CheckReuseProof.once_instruction with (n:=n); symmetry; exact Q|].
    intros z E. injection E as <-. now left. }
  rewrite lower_same. unfold later,once. now rewrite (lookup_known _ _ _ _ Nd Plan base Kb).
Qed.

Local Lemma renewable_same rs p lo hi al ql qh : CheckGuardProof.known_value f p ->
  hull_renewable rs later p lo hi al ql qh = hull_renewable rs once p lo hi al ql qh.
Proof.
  intros K. unfold hull_renewable. destruct ql as [nl| |],qh as [nh| |]; try same_term.
  destruct (lookup nl rs) as [[[[pl ll] hl] al1]|]; try same_term.
  destruct (lookup nh rs) as [[[[ph lh] hh] al2]|]; try same_term.
  now rewrite !distance_same.
Qed.

Local Lemma covered_same i q p lo al live :
  (forall fa, In fa live -> CheckGuardProof.known_value f (f_p fa)) ->
  hull_covered i q p lo al live later = hull_covered i q p lo al live once.
Proof.
  intros K. unfold hull_covered. destruct (raw_access i) as [[[[q' t] off] r]|]; [|reflexivity].
  destruct (access_size_align t) as [size aln].
  match goal with |- context [flat_map ?g live] =>
    match goal with |- _ = ?rhs => match rhs with context [flat_map ?h live] =>
      replace (flat_map g live) with (flat_map h live); [reflexivity|] end end end.
  apply CheckGuardProof.flat_map_ext_in. intros fa J. now rewrite distance_same by auto.
Qed.
End Queries.

Local Opaque guard_chain pointer_distance offset_interval lower_chain guard_covers
  limit_covers hull_covered hull_renewable.

(** ## Module signatures and structural checks *)

(** The validator resolves calls using the callee’s signature and variadic status.
    Hoisting preserves both and leaves the caller’s arguments in place. *)

Local Lemma flat_edited {X} (get : inst -> list X) sites l j ins :
  (forall i t, unchanged_shape i t -> get t = get i) ->
  flat_map get (limited_insts sites l j ins) = flat_map get ins.
Proof.
  intros Same. induction (limited_shape sites l j ins) as [|x y xs ys H Rel IHForall2]; cbn [flat_map]; [reflexivity|].
  now rewrite (Same _ _ H),IHForall2.
Qed.

Local Lemma inst_test sites gs b (test : inst -> bool) :
  (forall i t, unchanged_shape i t -> test t = test i) ->
  (forall gd, test (limit_inst gd) = false) ->
  existsb test (b_insts (rewritten_block sites gs b)) = existsb test (b_insts b).
Proof.
  intros Sh Extra. unfold rewritten_block; cbn [b_insts]. rewrite existsb_app.
  assert (A : forall ds, existsb test (map limit_inst ds) = false).
  { induction ds; [reflexivity|]. cbn [map existsb]. now rewrite Extra,IHds. }
  rewrite A,orb_false_r. induction (limited_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2];
    cbn [existsb]; [reflexivity|]. now rewrite (Sh _ _ H),IHForall2.
Qed.

Local Lemma inst_all sites gs b (test : inst -> bool) :
  (forall i t, unchanged_shape i t -> test t = test i) ->
  (forall gd, test (limit_inst gd) = true) ->
  forallb test (b_insts (rewritten_block sites gs b)) = forallb test (b_insts b).
Proof.
  intros Sh Extra. unfold rewritten_block; cbn [b_insts]. rewrite forallb_app.
  assert (A : forall ds, forallb test (map limit_inst ds) = true).
  { induction ds; [reflexivity|]. cbn [map forallb]. now rewrite Extra,IHds. }
  rewrite A,andb_true_r. induction (limited_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2];
    cbn [forallb]; [reflexivity|]. now rewrite (Sh _ _ H),IHForall2.
Qed.

Local Ltac on_shape := intros i t [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity.

Local Lemma edited_variadic f sites gs : variadic_func (edited f sites gs) = variadic_func f.
Proof. unfold variadic_func. f_equal. apply CheckGuardProof.exists_map_blocks. intros b _. apply inst_test; [on_shape|reflexivity]. Qed.

Local Lemma edited_setjmp f sites gs : setjmp_func (edited f sites gs) = setjmp_func f.
Proof. unfold setjmp_func. apply CheckGuardProof.exists_map_blocks. intros b _. apply inst_test; [on_shape|reflexivity]. Qed.

Local Lemma edited_calls f sites gs n : calls_global (IFunc (edited f sites gs)) n = calls_global (IFunc f) n.
Proof. unfold calls_global. apply CheckGuardProof.exists_map_blocks. intros b _. apply inst_test; [on_shape|reflexivity]. Qed.

Local Lemma edited_extended f sites gs : extended_crosses (edited f sites gs) = extended_crosses f.
Proof.
  unfold extended_crosses. cbv zeta. f_equal. apply CheckGuardProof.exists_map_blocks. intros b _. f_equal.
  apply inst_test; [on_shape|reflexivity].
Qed.

Local Lemma edited_proof_classes f sites gs : proof_class_defs (edited f sites gs) = proof_class_defs f.
Proof.
  unfold proof_class_defs. f_equal. apply CheckGuardProof.forall_map_blocks. intros b _. f_equal.
  apply inst_all; [on_shape|reflexivity].
Qed.

Local Definition checked_body f := existsb (fun b =>
  existsb checked_inst (b_insts b) || checked_jump (b_jump b)) (fn_blocks f).

Local Lemma checked_original f sites gs doms : plan_for f doms sites gs ->
  checked_body (edited f sites gs) = checked_body f.
Proof.
  intros Plan. destruct gs as [|gd gs].
  - unfold checked_body. apply CheckGuardProof.exists_map_blocks. intros b _. f_equal.
    unfold rewritten_block. cbn [b_insts limits_for map filter]. rewrite app_nil_r.
    induction (limited_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2]; cbn [existsb]; [reflexivity|].
    destruct H as [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; now rewrite IHForall2.
  - destruct (proj1 (proj2 Plan) gd (or_introl eq_refl)) as (_ & _ & c & _ & Src & _).
    destruct Src as (b & pre & q & hi & r & al & p & post & lp & olo & ohi & B & E & _).
    assert (Checked : existsb checked_inst (b_insts b) = true).
    { apply existsb_exists. exists (Let q A (Check 0 hi r al) [p]).
      split; [rewrite E; apply in_or_app; right; now left|reflexivity]. }
    transitivity true; [|symmetry]; unfold checked_body; apply existsb_exists.
    + exists (rewritten_block sites (gd::gs) b). split; [now apply in_map|].
      apply orb_true_iff. left. unfold rewritten_block. cbn [b_insts]. rewrite existsb_app.
      apply orb_true_iff; left. clear E. revert Checked. induction (limited_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2];
        cbn [existsb]; [auto|]. destruct H as [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)];
        [destruct (checked_inst y); auto|reflexivity].
    + exists b. rewrite Checked. auto.
Qed.

Local Lemma public_function f :
  let g := hoist_checks_func f in fn_name g = fn_name f /\ fn_linkage g = fn_linkage f /\
  fn_params g = fn_params f /\ fn_ret g = fn_ret f /\ variadic_func g = variadic_func f /\
  (forall n, calls_global (IFunc g) n = calls_global (IFunc f) n) /\ checked_body g = checked_body f.
Proof.
  destruct (function_plan f) as [->|(doms & sites & gs & BD & Nd & Sj & Plan & ->)];
    [repeat split|]. repeat split; [apply edited_variadic|apply edited_calls|exact (checked_original _ _ _ _ Plan)].
Qed.

Local Lemma module_queries md n :
  let out := hoist_checks_module md in
  (direct_sig n out = direct_sig n md /\ find_alias n out = find_alias n md) /\
  init_entry_named out n = init_entry_named md n /\
  first_func_linkage n out = first_func_linkage n md /\ first_data_linkage n out = first_data_linkage n md.
Proof.
  unfold hoist_checks_module,init_entry_named. induction md as [|it md IH]; [repeat split|].
  destruct IH as ([Sig Alias] & Init & F & D). destruct it as [f| | |];
    cbn [map hoist_checks_item direct_sig find_alias existsb first_func_linkage first_data_linkage].
  1: { destruct (public_function f) as (N & K & P0 & R & Va & _).
    rewrite N,K,P0,R,Va,Sig,Alias,Init,F,D. repeat split. }
  all: rewrite ?Sig,?Alias,?Init,?F,?D; repeat split.
Qed.

Local Lemma local_global_same md n : local_global (hoist_checks_module md) n = local_global md n.
Proof. destruct (module_queries md n) as (_ & _ & F & D). unfold local_global. now rewrite F,D. Qed.

Local Lemma module_checked_same md : module_checked (hoist_checks_module md) = module_checked md.
Proof.
  unfold module_checked,hoist_checks_module. apply CheckGuardProof.exists_map_blocks. intros [f| | |] _; try reflexivity.
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (public_function f))))))).
Qed.

Local Lemma module_names_same md : unique_names (hoist_checks_module md) = unique_names md.
Proof.
  unfold unique_names,hoist_checks_module. match goal with |- context [fold_left ?s _ _] =>
    enough (H : forall a, fold_left s (map hoist_checks_item md) a = fold_left s md a) by now rewrite H end.
  induction md as [|it md IH]; intro a; [reflexivity|].
  cbn [map fold_left]. rewrite IH. f_equal. destruct a as [m|]; [|reflexivity].
  destruct it as [f| | |]; try reflexivity. cbn [hoist_checks_item Validate.defined_name].
  now rewrite (proj1 (public_function f)).
Qed.

Local Lemma module_calls_same md n seen :
  let test := fun it => match item_name it with Some g => negb (name_eqb g n) && calls_global it n | None => false end in
  existsb test (first_funcs seen (hoist_checks_module md)) = existsb test (first_funcs seen md).
Proof.
  intros test. unfold hoist_checks_module. revert seen. induction md as [|it md IH]; intros seen; [reflexivity|].
  destruct it as [f| | |]; cbn [map hoist_checks_item first_funcs]; try apply IH.
  - destruct (public_function f) as (N & _ & _ & _ & _ & Calls & _).
    rewrite N. destruct (Validate.mem (fn_name f) seen); [apply IH|].
    cbn [existsb test item_name]. now rewrite N, Calls, IH.
  - destruct (Validate.mem _ seen); [apply IH|]. cbn [existsb]. now rewrite IH.
Qed.

Local Lemma data_same md n lk a its : valid_data (hoist_checks_module md) n lk a its = valid_data md n lk a its.
Proof.
  pose proof (module_queries md) as Q.
  unfold valid_data,data_names_ok,func_named,local_global.
  assert (Items : forallb (fun it => match it with Sym s _ => negb (init_entry_named (hoist_checks_module md) s) | _ => true end) its =
                  forallb (fun it => match it with Sym s _ => negb (init_entry_named md s) | _ => true end) its).
  { apply PizlonateProof.forallb_same. intros it _. destruct it; try reflexivity. now rewrite (proj1 (proj2 (Q _))). }
  rewrite Items. destruct lk; try reflexivity.
  all: try (rewrite (proj1 (proj2 (proj2 (Q n)))), (proj2 (proj2 (proj2 (Q n)))); reflexivity).
  destruct its as [|it [|next rest]]; try reflexivity. destruct it; try reflexivity.
  now rewrite (proj1 (proj2 (proj2 (Q _)))).
Qed.

Local Lemma alias_same md n lk tg : valid_alias (hoist_checks_module md) n lk tg = valid_alias md n lk tg.
Proof.
  unfold valid_alias,func_named,data_named. rewrite module_calls_same.
  destruct (module_queries md n) as (_ & _ & Fn & Dn).
  destruct (module_queries md tg) as (_ & _ & Ft & Dt). now rewrite Fn,Dn,Ft,Dt.
Qed.

Local Lemma flat_block_observation {X} (get : inst -> list X) sites gs b :
  (forall i t, unchanged_shape i t -> get t = get i) ->
  (forall gd, get (limit_inst gd) = []) ->
  flat_map get (b_insts (rewritten_block sites gs b)) = flat_map get (b_insts b).
Proof.
  intros Sh Extra. unfold rewritten_block; cbn [b_insts]. rewrite flat_map_app,flat_edited by exact Sh.
  rewrite CheckGuardProof.flat_after_map. replace (flat_map _ (limits_for gs (b_label b))) with (@nil X);
    [apply app_nil_r|]. induction (limits_for gs (b_label b)); cbn [flat_map]; [reflexivity|].
  now rewrite Extra, <- IHl.
Qed.

Local Lemma class_permutation f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  Permutation (temp_defs (edited f sites gs)) (temp_defs f ++ map (fun gd => (ld_name gd,L)) gs).
Proof.
  intros Nd Plan. pose proof (plan_permutation _ _ _ _ Nd Plan) as Pm.
  unfold temp_defs,edited,CheckGuardProof.with_blocks. cbn [fn_params fn_blocks].
  rewrite CheckGuardProof.flat_after_map, <- app_assoc. apply Permutation_app_head.
  eapply Permutation_trans; [apply collect_extras|]. apply Permutation_app.
  - apply Permutation_refl'. apply CheckGuardProof.flat_map_ext_in. intros b _. f_equal.
    unfold rewritten_block; cbn [b_insts limits_for map filter]. rewrite app_nil_r.
    apply flat_edited. on_shape.
  - eapply Permutation_trans; [apply Permutation_flat_map; exact Pm|].
    clear Pm Plan. induction gs as [|gd gs IH]; [reflexivity|]. now apply perm_skip.
Qed.

Local Lemma classes_plan f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  temp_classes_ok (temp_defs f) = true ->
  let out := edited f sites gs in
  temp_classes_ok (temp_defs out) = true /\
  (forall n k, lookup n (temp_defs f) = Some k -> lookup n (temp_defs out) = Some k) /\
  (forall gd, In gd gs -> lookup (ld_name gd) (temp_defs out) = Some L).
Proof.
  intros Nd Plan Tc out. pose proof (class_permutation _ _ _ _ Nd Plan) as Pm. fold out in Pm.
  assert (Sep : forall gd k, In gd gs -> ~ In (ld_name gd,k) (temp_defs f)).
  { intros gd k J H. assert (K := in_map fst _ _ H).
    rewrite <- CheckReuseProof.definition_keys in K. apply in_map_iff in K as [[n d] [Eq K]].
    cbn [fst] in Eq. subst n. pose proof (CheckGuardProof.all_defs_names _ _ _ K).
    pose proof (fresh_in_plan _ _ _ _ Plan gd J). congruence. }
  assert (Members : forall n k, In (n,k) (temp_defs out) <->
     In (n,k) (temp_defs f) \/ exists gd, In gd gs /\ ld_name gd = n /\ k = L).
  { intros n k. split.
    - intro H. apply (Permutation_in _ Pm),in_app_or in H as [H|H]; [auto|].
      apply in_map_iff in H as [gd [E J]]. injection E as En Ek. eauto.
    - intros [H|[gd [J [<- ->]]]]; apply (Permutation_in _ (Permutation_sym Pm)),in_or_app;
        [auto|right; apply in_map_iff; eauto]. }
  assert (OK : temp_classes_ok (temp_defs out) = true).
  { apply PizlonateProof.agree_classes.
    { intros n k H. apply Members in H as [Old|[gd [J [<- _]]]].
      - exact (PizlonateProof.classes_allowed _ _ _ Tc Old).
      - exact (proj2 (proj1 (proj1 (proj2 Plan) gd J))). }
    apply PizlonateProof.classes_agree in Tc.
    intros n k h K H. apply Members in K,H. destruct K as [K|[gd [J [<- ->]]]],
      H as [H|[gd' [J' [E ->]]]].
    - exact (Tc n k h K H).
    - subst n. exfalso. exact (Sep gd' k J' K).
    - exfalso. exact (Sep gd h J H).
    - reflexivity. }
  split; [exact OK|]. split.
  - intros n k H. apply (HalfCheckProof.temp_classes_ok_lookup _ _ _ OK),Members. left.
    now apply PizlonateProof.lookup_member.
  - intros gd J. apply (HalfCheckProof.temp_classes_ok_lookup _ _ _ OK),Members. right. eauto.
Qed.

Local Lemma rewrite_split sites l pre i rest j :
  limited_insts sites l j (pre ++ i :: rest) =
    limited_insts sites l j pre ++ edit_inst sites l (j + CheckGuardProof.pos pre) i ::
      limited_insts sites l (j + CheckGuardProof.pos pre + 1) rest.
Proof.
  revert j. induction pre as [|a pre IH]; intro j; cbn [limited_insts app].
  - unfold CheckGuardProof.pos. cbn [length]. now rewrite Z.add_0_r.
  - unfold CheckGuardProof.pos. cbn [length]. rewrite IH. unfold CheckGuardProof.pos. replace (j+1+Z.of_nat (length pre))
      with (j+Z.of_nat (S (length pre))) by lia. reflexivity.
Qed.

Local Lemma rewrite_length sites l j ins : length (limited_insts sites l j ins) = length ins.
Proof. revert j. induction ins; intros; cbn [length limited_insts]; auto. Qed.

Local Lemma valid_base md f doms c : CheckReuseProof.body_types md f ->
  source_candidate f doms c -> valid_use (temp_defs f) P (Tmp (hc_base c)) = true.
Proof.
  intros V (b & pre & q & hi & r & al & p & post & lp & lo & hi' &
    B & E & _ & _ & _ & _ & _ & _ & _ & _ & Base & Size & Chain & Fit).
  pose proof (V b (Let q A (Check 0 hi r al) [p]) B ltac:(rewrite E; apply in_or_app; right; now left)) as T.
  cbn [valid_inst op_arg_classes combine forallb fst snd length andb] in T.
  repeat rewrite andb_true_iff in T.
  eapply lower_typed; [exact V|exact (proj1 (proj2 (proj2 T)))|exact Chain].
Qed.

Local Lemma cfg_edited sites gs bs :
  func_cfg (map (rewritten_block sites gs) bs) = func_cfg bs.
Proof.
  destruct bs as [|b bs]; [reflexivity|].
  unfold func_cfg. cbn [map]. change (rewritten_block sites gs b :: map (rewritten_block sites gs) bs)
    with (map (rewritten_block sites gs) (b :: bs)).
  now rewrite !map_map,CheckGuardProof.flat_after_map.
Qed.

Local Lemma preds_edited sites gs bs l :
  preds_of (map (rewritten_block sites gs) bs) l = preds_of bs l.
Proof.
  unfold preds_of. induction bs as [|b bs IH]; [reflexivity|].
  cbn [map filter]. change (b_jump (rewritten_block sites gs b)) with (b_jump b).
  destruct (Validate.mem l (succ_labels (b_jump b))); cbn [map]; rewrite IH; reflexivity.
Qed.

Local Lemma new_blocks_valid md f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  temp_classes_ok (temp_defs f) = true -> forallb (valid_block md f (temp_defs f)) (fn_blocks f) = true ->
  let out := edited f sites gs in
  forallb (valid_block (hoist_checks_module md) out (temp_defs out)) (fn_blocks out) = true.
Proof.
  intros Nd Plan Tc V out. pose proof (CheckReuseProof.block_input_types _ _ V) as Typed.
  destruct (classes_plan _ _ _ _ Nd Plan Tc) as [Tc' [Ext New]]. fold out in Ext,New.
  apply forallb_forall. intros t J. apply in_map_iff in J as [b [<- B]].
  apply (proj1 (forallb_forall _ _) V) in B as Block. unfold valid_block in Block |- *.
  change (fn_blocks out) with (map (rewritten_block sites gs) (fn_blocks f)).
  cbn [rewritten_block b_phis b_label b_jump b_insts]. rewrite preds_edited.
  repeat rewrite andb_true_iff in Block |- *. destruct Block as [[[Ph Ins] Jump] Pred].
  repeat split; [| | |exact Pred].
  - apply forallb_forall. intros ph J. eapply PizlonateProof.valid_phi_mono; [exact Ext|].
    exact (proj1 (forallb_forall _ _) Ph _ J).
  - rewrite forallb_app,andb_true_iff. split.
    + assert (Scan : forall ins j, forallb (valid_inst md (temp_defs f)) ins = true ->
          forallb (valid_inst (hoist_checks_module md) (temp_defs out)) (limited_insts sites (b_label b) j ins) = true).
      { induction ins as [|i ins IH]; intros j V0; [reflexivity|]. apply andb_true_iff in V0 as [Vi Rest].
        apply andb_true_iff. split; [|now apply IH].
        pose proof (PizlonateEvidenceProof.valid_inst_mono _ _ _ _ i
          (func_sig_ext _ _ (fun n => proj1 (module_queries md n))) (fun n => proj1 (proj2 (module_queries md n))) Ext Vi) as VT.
        change (valid_inst (hoist_checks_module md) (temp_defs out) (edit_inst sites (b_label b) j i) = true).
        destruct (edit_cases sites (b_label b) j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)];
          [exact VT|]. destruct (proj2 (proj2 Plan) _ _ _ F) as (c & gd & _ & _ & Gd & <- & _).
        cbn [valid_inst op_arg_classes combine forallb snd fst length andb] in VT |- *.
        assert (Use : valid_use (temp_defs out) L (Tmp (ld_name gd)) = true)
          by (unfold valid_use; now rewrite New).
        rewrite Use. exact VT. }
      now apply Scan.
    + apply forallb_forall. intros t J. apply in_map_iff in J as [gd [<- J]].
      apply filter_In in J as [Gd _]. destruct (proj1 (proj2 Plan) _ Gd) as [_ [Fit [c [Base [Src _]]]]].
      cbn [limit_inst valid_inst op_arg_classes combine forallb fst snd length andb op_result_ok class_eqb Nat.eqb].
      rewrite Fit,Base. cbn [andb]. rewrite andb_true_r. eapply PizlonateEvidenceProof.valid_use_mono; [exact Ext|].
      eapply valid_base; eauto.
  - eapply (PizlonateProof.valid_jump_mono f out); [reflexivity| |exact Ext|exact Jump].
    unfold labels,out,edited,CheckGuardProof.with_blocks. cbn [fn_blocks]. now rewrite map_map.
Qed.

(** ## Definition sites *)

(** A limit reads its base at the end of its placement block. A base
    defined in that block is already available there because every
    original definition comes before the appended instructions. *)

Local Lemma edit_defs sites l j i : inst_temp_defs (edit_inst sites l j i) = inst_temp_defs i.
Proof. destruct (edit_cases sites l j i) as [->|(? & ? & ? & ? & ? & ? & ? & -> & _ & ->)]; reflexivity. Qed.

Local Lemma keep_position f sites gs n s : CheckGuardProof.at_name f n s -> CheckGuardProof.at_name (edited f sites gs) n s.
Proof.
  unfold CheckGuardProof.at_name,PizlonateProof.located. intros [H|(b & B & [Ph|(pre & i & rest & k & E & Def & ->)])].
  - now left.
  - right. exists (rewritten_block sites gs b). split; [now apply in_map|]. now left.
  - right. exists (rewritten_block sites gs b). split; [now apply in_map|]. right.
    exists (limited_insts sites (b_label b) 0 pre),(edit_inst sites (b_label b) (CheckGuardProof.pos pre) i),
      (limited_insts sites (b_label b) (CheckGuardProof.pos pre+1) rest ++ map limit_inst (limits_for gs (b_label b))),k.
    unfold rewritten_block; cbn [b_label b_insts]. rewrite E,rewrite_split,Z.add_0_l, <- app_assoc,edit_defs.
    unfold PizlonateProof.pos. rewrite rewrite_length. auto.
Qed.

Local Lemma keep_use f sites gs doms l j j' n : j <= j' ->
  dominated_use (temp_sites f) doms l j n = true ->
  dominated_use (temp_sites (edited f sites gs)) doms l j' n = true.
Proof.
  intros Le U. apply CheckGuardProof.use_position in U as [s [S0 D]]. apply CheckGuardProof.use_position. exists s.
  split; [now apply keep_position|]. destruct s as [|d i]; [reflexivity|]. cbn [site_dominates] in *.
  destruct (name_eqb d l); [apply Z.ltb_lt in D; apply Z.ltb_lt; lia|exact D].
Qed.

Local Lemma limit_position f sites gs gd :
  In gd gs -> In (ld_place gd) (map b_label (fn_blocks f)) ->
  exists j, CheckGuardProof.at_name (edited f sites gs) (ld_name gd) (SAt (ld_place gd) j).
Proof.
  intros J B. apply in_map_iff in B as [b [Lab B]].
  assert (In gd (limits_for gs (b_label b))) by (apply filter_In; rewrite Lab,term_eqb_refl; auto).
  apply in_split in H as [pre [rest E]].
  set (prefix := limited_insts sites (b_label b) 0 (b_insts b) ++ map limit_inst pre).
  exists (CheckGuardProof.pos prefix). right. exists (rewritten_block sites gs b). split; [now apply in_map|].
  right. exists prefix,(limit_inst gd),(map limit_inst rest),L.
  unfold prefix,rewritten_block. cbn [b_label b_insts]. rewrite E,map_app, <- app_assoc,Lab.
  split; [reflexivity|]. split; [now left|reflexivity].
Qed.

Local Lemma limit_base_use f doms sites gs b gd j :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  In b (fn_blocks f) -> In gd gs -> ld_place gd = b_label b -> CheckGuardProof.pos (b_insts b) <= j ->
  dominated_use (temp_sites (edited f sites gs)) doms (b_label b) j (ld_base gd) = true.
Proof.
  intros Nd Plan B J Place Le. destruct (proj1 (proj2 Plan) gd J) as (_ & _ & c & Base & Src & _ & _ & _ & Avail).
  destruct Src as (blk & pre & q & hi & r & al & p & post & lp & lo & hi' & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & GB & _).
  apply guard_base_spec in GB as [_ [[Par|[dl [Dl _]]] _]]. all: rewrite Base; apply CheckGuardProof.use_position.
  - exists SParam. split; [apply keep_position; now apply CheckGuardProof.parameter_site|reflexivity].
  - destruct (CheckGuardProof.definition_in_block _ _ _ Dl) as (b0 & i & B0 & Lab & Lt & S0).
    exists (SAt dl i). split; [now apply keep_position|]. cbn [site_dominates].
    destruct (name_eqb dl (b_label b)) eqn:E; [|rewrite <- Place; now apply Avail].
    apply term_eqb_eq in E. assert (b0 = b) by
      (eapply CheckGuardProof.same_label; [apply PizlonateProof.nodup_names; exact Nd|exact B0|exact B|congruence]).
    subst b0. apply Z.ltb_lt. lia.
Qed.

Local Lemma limit_read_use f doms sites gs l j gn :
  block_intervals (fn_blocks f) = Some doms -> plan_for f doms sites gs ->
  nm_find (CheckRenew.site_key l j) sites = Some gn ->
  dominated_use (temp_sites (edited f sites gs)) doms l j gn = true.
Proof.
  intros BD Plan F. destruct (proj2 (proj2 Plan) _ _ _ F)
    as (c & gd & Lab & _ & J & <- & _ & Src & _ & Blk & X & _).
  destruct Src as (b & pre & q & hi & r & al & p & post & lp & lo & hi' &
    _ & _ & _ & _ & _ & Dh & Ne & Hl & _).
  destruct (fn_blocks f) as [|e bs] eqn:Bs; [discriminate|].
  pose proof (dominates_trans _ _ _ BD _ _ _ X Dh) as Xh. rewrite Lab in Hl.
  pose proof (dominates_trans _ _ _ BD _ _ _ Xh Hl) as Xl.
  assert (N : ld_place gd <> l).
  { intros E. rewrite E in Xh. pose proof (dom_antisym _ _ _ BD _ _ Xh Hl) as Eq.
    rewrite <- Eq in Dh. rewrite E in X. apply Ne. rewrite <- Eq. exact (dom_antisym _ _ _ BD _ _ Dh X). }
  rewrite <- Bs in Blk. destruct (limit_position f sites _ _ J Blk) as [k S0].
  apply CheckGuardProof.use_position. exists (SAt (ld_place gd) k). split; [exact S0|].
  cbn [site_dominates]. now rewrite (proj2 (name_eqb_false _ _) N).
Qed.

Local Lemma rewritten_uses sites l j i n : In n (inst_uses (edit_inst sites l j i)) ->
  In n (inst_uses i) \/ nm_find (CheckRenew.site_key l j) sites = Some n.
Proof.
  destruct (edit_cases sites l j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)]; [auto|].
  cbn [inst_uses]. rewrite !CheckReuseProof.temps_operand. cbn [In]. intuition congruence.
Qed.

Local Lemma output_pos sites gs b : CheckGuardProof.pos (b_insts b) <= CheckGuardProof.pos (b_insts (rewritten_block sites gs b)).
Proof. unfold CheckGuardProof.pos,rewritten_block. cbn [b_insts]. rewrite length_app,rewrite_length. lia. Qed.

Local Lemma output_at sites gs b pre i post :
  b_insts (rewritten_block sites gs b) = pre ++ i::post ->
  (exists left x right, b_insts b = left ++ x::right /\ CheckGuardProof.pos pre = CheckGuardProof.pos left /\
                        i = edit_inst sites (b_label b) (CheckGuardProof.pos left) x) \/
  (exists gd, In gd (limits_for gs (b_label b)) /\ i = limit_inst gd /\ CheckGuardProof.pos (b_insts b) <= CheckGuardProof.pos pre).
Proof.
  unfold rewritten_block; cbn [b_insts]. intro E.
  set (ins := b_insts b) in *. destruct (lt_dec (length pre) (length ins)) as [Lt|Ge].
  - destruct (nth_error ins (length pre)) as [x|] eqn:Ix; [|apply nth_error_None in Ix; lia].
    apply nth_error_split in Ix as [left [right [Ins Len]]]. left. exists left,x,right.
    split; [exact Ins|]. split; [unfold CheckGuardProof.pos; lia|].
    rewrite Ins,rewrite_split,Z.add_0_l, <- app_assoc in E. symmetry.
    eapply CheckGuardProof.prefix_index; [exact E|unfold CheckGuardProof.pos; rewrite rewrite_length; lia].
  - right. assert (J : In i (map limit_inst (limits_for gs (b_label b)))).
    { pose proof (f_equal (fun xs => nth_error xs (length pre)) E) as H.
      cbv beta in H. rewrite !nth_error_app2 in H by (rewrite ?rewrite_length; lia).
      rewrite Nat.sub_diag in H. eapply nth_error_In. exact H. }
    apply in_map_iff in J as [gd [<- J]]. exists gd. split; [exact J|]. split; [reflexivity|unfold CheckGuardProof.pos; lia].
Qed.

Local Lemma definitions_still_dominate f doms sites gs :
  block_intervals (fn_blocks f) = Some doms -> no_dups (map b_label (fn_blocks f)) = true ->
  plan_for f doms sites gs -> definitions_dominate f doms = true ->
  definitions_dominate (edited f sites gs) doms = true.
Proof.
  intros BD Nd Plan H. set (out := edited f sites gs).
  change (PizlonateProof.dom_check b_label b_phis b_insts b_jump inst_uses
     (temp_sites f) doms (fn_blocks f) = true) in H.
  change (PizlonateProof.dom_check b_label b_phis b_insts b_jump inst_uses
     (temp_sites out) doms (fn_blocks out) = true).
  unfold PizlonateProof.dom_check in *. change (fn_blocks out)
    with (map (rewritten_block sites gs) (fn_blocks f)). rewrite map_map.
  rewrite forallb_forall in H |- *. intros t J. apply in_map_iff in J as [b [<- B]].
  specialize (H _ B). change (b_label (rewritten_block sites gs b)) with (b_label b) in *.
  destruct (negb (is_reachable doms (b_label b))); [reflexivity|].
  apply andb_true_iff in H as [U Ph]. apply andb_true_iff; split.
  - apply PizlonateProof.scan_spec in U as [Body End]. apply PizlonateProof.scan_spec; split.
    + intros pre i post n E Read. rewrite Z.add_0_l. change (PizlonateProof.pos pre) with (CheckGuardProof.pos pre).
      destruct (output_at _ _ _ _ _ _ E) as [(left & x & right & Ins & Sz & ->)|(gd & J & -> & Le)].
      * rewrite Sz. apply rewritten_uses in Read as [Read|F].
        -- specialize (Body _ _ _ _ Ins Read). rewrite Z.add_0_l in Body.
           eapply keep_use; [apply Z.le_refl|exact Body].
        -- exact (limit_read_use _ _ _ _ _ _ _ BD Plan F).
      * destruct Read as [<-|[]]. apply filter_In in J as [J Place]. apply term_eqb_eq in Place.
        exact (limit_base_use _ _ _ _ _ _ _ Nd Plan B J Place Le).
    + intros n Read. specialize (End n Read). rewrite Z.add_0_l in End |- *.
      eapply keep_use; [apply output_pos|exact End].
  - rewrite forallb_forall in Ph |- *. intros [d k ps] J. specialize (Ph (Phi d k ps) J).
    unfold PizlonateProof.phi_uses_ok in *. rewrite forallb_forall in Ph |- *.
    intros [l v] Pair. specialize (Ph _ Pair). cbn [fst snd] in *.
    destruct v as [n| |]; [|reflexivity|reflexivity]. destruct (is_reachable doms l); [|reflexivity].
    pose proof (PizlonateProof.ends_pair b_label (fun b => CheckGuardProof.pos (b_insts b))
      (fun b => CheckGuardProof.pos (b_insts (rewritten_block sites gs b)))) as Ends.
    specialize (Ends (fn_blocks f) l). cbv zeta in Ends.
    change (fun b => (b_label (rewritten_block sites gs b),PizlonateProof.pos (b_insts (rewritten_block sites gs b))))
      with (fun b => (b_label b,CheckGuardProof.pos (b_insts (rewritten_block sites gs b)))).
    change (@PizlonateProof.pos inst) with (@CheckGuardProof.pos inst) in Ph.
    destruct (nm_find l (nm_of_list (map (fun b => (b_label b,CheckGuardProof.pos (b_insts b))) (fn_blocks f)))) as [x|];
    destruct (nm_find l (nm_of_list (map (fun b => (b_label b,CheckGuardProof.pos (b_insts (rewritten_block sites gs b)))) (fn_blocks f)))) as [y|];
      try contradiction; try reflexivity.
    destruct Ends as (z & Jz & <- & -> & ->). eapply keep_use; [apply output_pos|exact Ph].
Qed.

Local Lemma block_flat_map {X} (get : inst -> list X) f sites gs :
  (forall i t, unchanged_shape i t -> get t = get i) ->
  (forall gd, get (limit_inst gd) = []) ->
  flat_map (fun b => flat_map get (b_insts b)) (fn_blocks (edited f sites gs)) =
  flat_map (fun b => flat_map get (b_insts b)) (fn_blocks f).
Proof. intros Sh Extra. unfold edited,CheckGuardProof.with_blocks; cbn [fn_blocks].
  rewrite CheckGuardProof.flat_after_map. apply CheckGuardProof.flat_map_ext_in. intros b _. now apply flat_block_observation.
Qed.

Local Lemma declarations_same b sites gs :
  PizlonateProof.declares PizlonateProof.alloc (b_insts (rewritten_block sites gs b)) =
  PizlonateProof.declares PizlonateProof.alloc (b_insts b).
Proof.
  unfold PizlonateProof.declares,rewritten_block; cbn [b_insts].
  match goal with |- flat_map ?get _ = _ =>
    enough (H : forall ins ds j start, flat_map get (PizlonateProof.numbered j
        (limited_insts sites (b_label b) start ins ++ map limit_inst ds)) =
        flat_map get (PizlonateProof.numbered j ins)) by apply H end.
  intros ins ds j.
  revert j. induction ins as [|i ins IH]; intros j start.
  - revert j. induction ds as [|gd ds Rest]; intro j; [reflexivity|]. exact (Rest (j+1)).
  - cbn [limited_insts app PizlonateProof.numbered flat_map fst snd]. rewrite IH.
    change (match nm_find (CheckRenew.site_key (b_label b) start) sites,i with
      | Some g, Let q A (Check lo hi r al) [p] => Let q A (CheckLimit lo hi r al) [p; Tmp g]
      | _,_ => i end) with (edit_inst sites (b_label b) start i).
    destruct (edit_shape sites (b_label b) start i) as [Eq|(? & ? & ? & ? & ? & ? & ? & E & T)];
      [now rewrite <- Eq|rewrite E in T |- *; now rewrite T].
Qed.

Local Lemma locals_still_valid f sites gs :
  valid_locals f = true -> valid_locals (edited f sites gs) = true.
Proof.
  intros V. rewrite PizlonateProof.checked_locals_form in V |- *.
  assert (Objs : local_objects (edited f sites gs) = local_objects f)
    by (unfold local_objects; apply block_flat_map; [on_shape|reflexivity]).
  rewrite Objs,edited_setjmp. unfold PizlonateProof.locals_for in V |- *.
  change (fn_blocks (edited f sites gs)) with (map (rewritten_block sites gs) (fn_blocks f)).
  destruct (fn_blocks f) as [|entry bs]; [exact V|]. cbn [map]. rewrite declarations_same.
  repeat rewrite andb_true_iff in V |- *. destruct V as [H [Len All]]. split; [exact H|]. split; [exact Len|].
  apply forallb_forall. intros t J. change (In t (map (rewritten_block sites gs) (entry :: bs))) in J.
  apply in_map_iff in J as [b [<- J]]. apply (proj1 (forallb_forall _ _) All) in J as Old.
  set (test := fun j x => PizlonateProof.declared_before (name_eqb (b_label b) (b_label entry)) (PizlonateProof.declares PizlonateProof.alloc (b_insts entry)) j (PizlonateProof.local_target x)).
  pose proof (proj1 (PizlonateProof.check_each_index test _) Old) as Before. apply (proj2 (PizlonateProof.check_each_index test _)).
  intros pre i post E. destruct (output_at _ _ _ _ _ _ E) as [(left & x & right & Ins & Sz & ->)|(gd & _ & -> & _)].
  - specialize (Before left x right Ins). change (PizlonateProof.pos pre) with (CheckGuardProof.pos pre).
    rewrite Sz. destruct (edit_shape sites (b_label b) (CheckGuardProof.pos left) x) as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)];
      [exact Before|reflexivity].
  - reflexivity.
Qed.

(** ## Evidence sources *)

(** A renewal can depend on another check elsewhere in the function.
    The validator indexes these checks by proof name and records getter
    positions and the future accesses that justify scheduled checks. *)

Local Lemma observe_block {X} f b sites gs (old new : inst -> list X) :
  In b (fn_blocks f) ->
  (forall i t, CheckGuardProof.occurs f i -> unchanged_shape i t -> new t = old i) ->
  (forall gd, In gd gs -> new (limit_inst gd) = []) ->
  flat_map new (b_insts (rewritten_block sites gs b)) = flat_map old (b_insts b).
Proof.
  intros B Sh Extra. unfold rewritten_block. cbn [b_insts]. rewrite flat_map_app,CheckGuardProof.flat_after_map.
  assert (N : forall ds, incl ds gs -> flat_map (fun x => new (limit_inst x)) ds = []).
  { induction ds as [|d ds IH]; intros Sub; [reflexivity|]. cbn [flat_map]. rewrite Extra by (apply Sub; now left).
    apply IH. intros x J. apply Sub; now right. }
  rewrite N,app_nil_r by (intros x H; now apply filter_In in H as [H _]).
  pose proof (limited_shape sites (b_label b) 0 (b_insts b)) as R.
  assert (Src : forall i, In i (b_insts b) -> CheckGuardProof.occurs f i) by (intros; exists b; auto).
  clear B. induction R as [|i t xs ys H R IH]; [reflexivity|]. cbn [flat_map].
  rewrite (Sh _ _ (Src _ (or_introl eq_refl)) H),IH; [reflexivity|intros; apply Src; now right].
Qed.

Local Lemma observe_function {X} f sites gs (old new : inst -> list X) :
  (forall i t, CheckGuardProof.occurs f i -> unchanged_shape i t -> new t = old i) ->
  (forall gd, In gd gs -> new (limit_inst gd) = []) ->
  flat_map (fun b => flat_map new (b_insts b)) (fn_blocks (edited f sites gs)) =
  flat_map (fun b => flat_map old (b_insts b)) (fn_blocks f).
Proof.
  intros Sh Ex. unfold edited,CheckGuardProof.with_blocks. cbn [fn_blocks]. rewrite CheckGuardProof.flat_after_map. apply CheckGuardProof.flat_map_ext_in.
  intros b B. eapply observe_block; eauto.
Qed.

Local Definition pointer_row once i :=
  match i with Let q A o args =>
    match proof_pointer o args with Some p => if once_has once q then [(q,p)] else [] | None => [] end
  | _ => [] end.

Local Definition renew_row once i := match renew_source once i with Some r => [r] | None => [] end.

Section Sources.
Variables (md : module) (f : func) (sites : nmap name) (gs : list limit_desc) (doms : nmap (Z*Z)).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites gs.
Let out := edited f sites gs.
Let once := single_definitions f.
Let later := single_definitions out.

Local Lemma old_has n : CheckGuardProof.mentioned f n -> once_has later n = once_has once n.
Proof. exact (lookup_known _ _ _ _ Nd Plan n). Qed.

Local Lemma pointers_same : proof_pointers out later = proof_pointers f once.
Proof.
  unfold proof_pointers. apply (observe_function f sites gs (pointer_row once) (pointer_row later));
    [|reflexivity]. intros i t Occ [<-|(q & lo & hi & r & al & p & gn & -> & ->)].
  - destruct i as [q k o vs| | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. unfold pointer_row. destruct (proof_pointer o vs); [|reflexivity].
    now rewrite old_has by (apply (proj1 (CheckGuardProof.let_mentioned _ _ _ _ _ Occ))).
  - unfold pointer_row. cbn [proof_pointer]. now rewrite old_has by (apply (proj1 (CheckGuardProof.let_mentioned _ _ _ _ _ Occ))).
Qed.

Local Lemma renew_operand o vs p lo hi al :
  CheckReuseProof.renew_args o vs = Some (p,lo,hi,al) -> In (Tmp p) vs.
Proof.
  destruct o; try discriminate; destruct vs as [|va [|vb [|vc xs]]]; try discriminate;
    destruct va; try discriminate; try (destruct vb; try discriminate); intro E;
    injection E as <- _ _ _; cbn [In]; auto.
Qed.

Local Lemma renews_same :
  flat_map (fun b => flat_map (renew_row later) (b_insts b)) (fn_blocks out) =
  flat_map (fun b => flat_map (renew_row once) (b_insts b)) (fn_blocks f).
Proof.
  apply observe_function; [|reflexivity]. intros i t Occ [<-|(q & lo & hi & r & al & p & gn & -> & ->)].
  - destruct i as [q k o vs| | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. unfold renew_row,renew_source. fold (CheckReuseProof.renew_args o vs).
    destruct (CheckReuseProof.renew_args o vs) as [[[[p lo] hi] al]|] eqn:R; [|reflexivity].
    destruct (CheckGuardProof.let_mentioned _ _ _ _ _ Occ) as [K V].
    rewrite (old_has q K),(old_has p (V _ (renew_operand _ _ _ _ _ _ R))). reflexivity.
  - destruct p as [n| |]; try reflexivity. cbn [renew_row renew_source].
    destruct (CheckGuardProof.let_mentioned _ _ _ _ _ Occ) as [K V].
    unfold renew_row,renew_source. now rewrite (old_has q K),(old_has n (V _ (or_introl eq_refl))).
Qed.

Local Lemma getters_same : repeated_getters (hoist_checks_module md) out doms later =
                            repeated_getters md f doms once.
Proof.
  rewrite !CheckReuseProof.getters_form.
  assert (Sites : CheckReuseProof.getter_sites (hoist_checks_module md) out = CheckReuseProof.getter_sites md f).
  { unfold CheckReuseProof.getter_sites,out,edited,CheckGuardProof.with_blocks; cbn [fn_blocks]. rewrite CheckGuardProof.flat_after_map.
    apply CheckGuardProof.flat_map_ext_in. intros b _. unfold rewritten_block. cbn [b_insts b_label].
    assert (Scan : forall ins ds j start,
      CheckReuseProof.getters_at (hoist_checks_module md) (b_label b) j
        (limited_insts sites (b_label b) start ins ++ map limit_inst ds) =
      CheckReuseProof.getters_at md (b_label b) j ins).
    { induction ins as [|i ins IH]; intros ds j start.
      - revert j. induction ds as [|gd ds Rest]; intro j; [reflexivity|exact (Rest (j+1))].
      - change (limited_insts sites (b_label b) start (i::ins)) with
          (edit_inst sites (b_label b) start i :: limited_insts sites (b_label b) (start+1) ins).
        cbn [app CheckReuseProof.getters_at]. rewrite IH.
        destruct (edit_shape sites (b_label b) start i) as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; [|reflexivity].
        assert (Same : CheckReuseProof.getter (hoist_checks_module md) i = CheckReuseProof.getter md i).
        { destruct i as [d k o args| | | | | | | | | |]; try reflexivity.
          destruct k; try reflexivity. destruct o; try reflexivity.
          destruct args as [|[| |g] [|]]; try reflexivity. unfold CheckReuseProof.getter. now rewrite local_global_same. }
        now rewrite Same. }
    apply Scan. }
  rewrite Sites. apply CheckGuardProof.flat_map_ext_in. intros [[[l j] n] g] J. unfold CheckReuseProof.getter_filter.
  apply CheckReuseProof.getter_origin in J as [b [B J]]. rewrite old_has; [reflexivity|].
  exact (proj1 (CheckGuardProof.let_mentioned _ _ _ _ _ (ex_intro _ _ (conj B J)))).
Qed.

Local Definition good_needs (fs : facts) := forall e, In e fs -> CheckGuardProof.mentioned f (fst e).

Local Lemma good_del n fs : good_needs fs -> good_needs (del n fs).
Proof. intros H e J. apply H. now apply filter_In in J as [J _]. Qed.

Local Lemma raise_same off sz fs e : CheckGuardProof.known_value f (fst e) -> good_needs fs ->
  raise_need later off sz fs e = raise_need once off sz fs e /\ good_needs (raise_need once off sz fs e).
Proof.
  intros K G. assert (E : exact_base later e = exact_base once e) by (apply (exact_same _ _ _ _ Nd Plan); exact K). unfold raise_need. rewrite E. split; [reflexivity|].
  destruct e as [[n| |] [lo hi]]; cbn [exact_base] in *; try exact G.
  destruct ((lo =? hi) && once_has once n); [|exact G].
  destruct (near_offset lo && near_offset (lo+off+sz)); [|exact G].
  assert (Put : good_needs (put n (lo+off+sz) fs)) by (unfold good_needs; eapply (CheckGuardProof.put_good (fun e => CheckGuardProof.mentioned f (fst e))); assumption).
  destruct (lookup n fs) as [x|]; [destruct (_ <=? x)|]; assumption.
Qed.

Local Lemma back_step i t fs : unchanged_shape i t -> good_needs fs ->
  ahead_step later (proof_pointers f once) t fs = ahead_step once (proof_pointers f once) i fs /\
  good_needs (ahead_step once (proof_pointers f once) i fs).
Proof.
  intros Shape G.
  assert (Transparent : ahead_transparent t = ahead_transparent i)
    by (destruct Shape as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Defs : inst_temp_defs t = inst_temp_defs i)
    by (destruct Shape as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  assert (Raw : raw_access t = raw_access i)
    by (destruct Shape as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  unfold ahead_step. rewrite Transparent,Defs,Raw. destruct (ahead_transparent i); [|split; [reflexivity|intros e []]].
  match goal with |- context [match first_some ?fn ?ds with Some d => del d fs | None => fs end] =>
    set (fs1 := match first_some fn ds with Some d => del d fs | None => fs end);
    assert (G1 : good_needs fs1) by (unfold fs1; destruct (first_some fn ds); auto using good_del) end.
  destruct (raw_access i) as [[[[q ty] off] r]|]; [|auto].
  destruct (lookup q (proof_pointers f once)) as [p|] eqn:Found; [|auto].
  assert (Chain : guard_chain later p = guard_chain once p) by apply (chain_same _ _ _ _ Nd Plan). rewrite Chain.
  pose proof (CheckGuardProof.ptrs_known _ _ _ Found) as K.
  assert (All : forall e, In e (guard_chain once p) -> CheckGuardProof.known_value f (fst e))
    by (intros; eapply CheckGuardProof.chain_known; eassumption).
  clear Chain. clearbody fs1. revert fs1 G1. induction (guard_chain once p) as [|e es IH]; intros fs1 G1; [auto|].
  cbn [fold_left]. destruct (raise_same off (fst (access_size_align ty)) fs1 e (All _ (or_introl eq_refl)) G1) as [-> Good].
  apply IH; auto. intros e' InE. apply All. now right.
Qed.

Local Lemma accept_same i t fs : CheckGuardProof.occurs f i -> unchanged_shape i t ->
  ahead_accepts later fs t = ahead_accepts once fs i.
Proof.
  intros Occ [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; [|reflexivity].
  destruct i as [q cls o vs| | | | | | | | | |]; try (cbn [ahead_accepts]; same_term).
  destruct cls; try (cbn [ahead_accepts]; same_term). destruct o; try (cbn [ahead_accepts]; same_term). destruct vs as [|p [|]]; try (cbn [ahead_accepts]; same_term).
  destruct (CheckGuardProof.let_mentioned _ _ _ _ _ Occ) as [Q V]. unfold ahead_accepts.
  assert (Chain : guard_chain later p = guard_chain once p) by apply (chain_same _ _ _ _ Nd Plan).
  rewrite (old_has _ Q),Chain.
  match goal with |- context [existsb ?a ?xs] =>
    match goal with |- _ = ?rhs => match rhs with context [existsb ?b xs] =>
      enough (E : existsb a xs = existsb b xs) by now rewrite E end end end.
  apply eq_true_iff_eq. rewrite !existsb_exists. split; intros [e [J H]]; exists e; split; auto;
    assert (E : exact_base later e = exact_base once e) by
      (apply (exact_same _ _ _ _ Nd Plan); eapply CheckGuardProof.chain_known; [exact (V p (or_introl eq_refl))|exact J]);
    cbv beta in H |- *; rewrite E in *; assumption.
Qed.

Local Lemma back_limit gd fs : In gd gs -> good_needs fs ->
  ahead_step later (proof_pointers f once) (limit_inst gd) fs = fs.
Proof.
  intros J G. assert (L : lookup (ld_name gd) fs = None).
  { destruct (lookup _ _) as [v|] eqn:E; auto. exfalso.
    apply PizlonateProof.lookup_member in E. specialize (G _ E).
    unfold CheckGuardProof.mentioned in G. cbn [fst] in G. rewrite (fresh_in_plan _ _ _ _ Plan _ J) in G. discriminate. }
  unfold ahead_step,limit_inst. cbn [ahead_transparent inst_temp_defs first_some fst raw_access].
  rewrite L. reflexivity.
Qed.

Let ptrs := proof_pointers f once.

Local Lemma back_suffix ds ins fs next js :
  incl ds gs -> good_needs fs ->
  exists nx, ahead_insts later ptrs (map limit_inst ds ++ ins) fs next js =
    ahead_insts later ptrs ins fs nx js.
Proof.
  revert next. induction ds as [|gd ds IH]; intros nx Sub G; [exists nx; reflexivity|].
  cbn [map app ahead_insts ahead_accepts limit_inst]. fold (limit_inst gd).
  pose proof (back_limit gd fs (Sub _ (or_introl eq_refl)) G) as E. fold ptrs in E. rewrite E.
  apply IH; [intros x J; apply Sub; now right|assumption].
Qed.

Local Lemma back_list xs ys : Forall2 unchanged_shape xs ys ->
  (forall i, In i xs -> CheckGuardProof.occurs f i) -> forall fs nx ny js ks,
  good_needs fs -> (nx = ny \/ nx = []) -> incl js ks ->
  let a := ahead_insts once ptrs xs fs nx js in
  let b := ahead_insts later ptrs ys fs ny ks in
  fst a = fst b /\ good_needs (fst a) /\ incl (snd a) (snd b).
Proof.
  intros R. induction R as [|i t xs ys Sh R IH]; intros Occ fs nx ny js ks G Next Sub;
    cbn [ahead_insts fst snd]; [auto|].
  destruct (back_step _ _ _ Sh G) as [E Good]. fold ptrs in E. rewrite E.
  apply IH; [intros x J; apply Occ; now right|exact Good|now left|].
  pose proof (accept_same _ _ ny (Occ _ (or_introl eq_refl)) Sh) as A0. rewrite A0.
  destruct Next as [Next|Next]; rewrite Next; [destruct (ahead_accepts once ny i)|rewrite CheckGuardProof.accepts_empty; destruct (ahead_accepts once ny i)];
    unfold incl in *; cbn [In] in *; intuition.
Qed.

Local Lemma back_meet_sets sets : (forall fs, In fs sets -> good_needs fs) ->
  good_needs (ahead_meet sets).
Proof.
  destruct sets as [|fs rest]; [intros _ e []|]. intros H e J. apply in_flat_map in J as [v [V J]].
  match type of J with context [match ?m with Some _ => _ | None => _ end] => destruct m end;
    [destruct J as [<-|[]]|contradiction]. exact (H _ (or_introl eq_refl) _ V).
Qed.

Local Definition good_entries (ins : list (name * facts)) :=
  forall e, In e ins -> good_needs (snd e).

Local Lemma back_edge_good order pos0 ins t : good_entries ins -> good_needs (ahead_edge order pos0 ins t).
Proof.
  intros G. destruct t as [l|l]; [|intros e []]. unfold ahead_edge.
  destruct (index_of l order 0),pos0; try (intros e []; fail).
  destruct (lookup l ins) as [fs|] eqn:E; [|intros e []].
  destruct (_ <? _)%nat; [|intros e []]. apply PizlonateProof.lookup_member in E. exact (G _ E).
Qed.

Local Lemma ahead_more : incl (ahead_justified f once) (ahead_justified out later).
Proof.
  unfold ahead_justified,ahead_fold. rewrite pointers_same. fold ptrs.
  change (fn_blocks out) with (map (rewritten_block sites gs) (fn_blocks f)).
  rewrite map_map,<- map_rev. change (fun b => b_label (rewritten_block sites gs b)) with b_label.
  set (order := map b_label (fn_blocks f)).
  assert (Go : forall bs, incl bs (fn_blocks f) -> forall ins js ks, good_entries ins -> incl js ks ->
    incl (snd (fold_left (ahead_block order once ptrs) bs (ins,js)))
      (snd (fold_left (ahead_block order later ptrs) (map (rewritten_block sites gs) bs) (ins,ks)))).
  { induction bs as [|b bs IH]; intros Bs ins js ks Entries Sub; [exact Sub|].
    cbn [fold_left map]. unfold ahead_block at 2 4.
    set (fs := ahead_meet (map (ahead_edge order (index_of (b_label b) order 0) ins) (jump_targets (b_jump b)))).
    assert (G : good_needs fs).
    { apply back_meet_sets. intros row J. apply in_map_iff in J as [t [<- _]]. now apply back_edge_good. }
    cbn [rewritten_block b_insts b_jump b_phis b_label]. fold fs. rewrite rev_app_distr,<- map_rev.
    destruct (back_suffix (rev (limits_for gs (b_label b))) (rev (limited_insts sites (b_label b) 0 (b_insts b))) fs [] ks) as [ny E].
    - intros gd J. apply in_rev in J. now apply filter_In in J as [J _].
    - exact G.
    - rewrite E. pose proof (HalfCheckProof.Forall2_rev _ _ _ (limited_shape sites (b_label b) 0 (b_insts b))) as R.
      pose proof (back_list _ _ R ltac:(intros i J; exists b; split; [apply Bs; now left|now apply in_rev]) fs [] ny js ks G (or_intror eq_refl) Sub) as Both.
      destruct (ahead_insts once _ _ _ _ _) as [entry as0].
      destruct (ahead_insts later ptrs (rev (limited_insts sites (b_label b) 0 (b_insts b))) fs ny ks) as [entry' as1]. cbn [fst snd] in Both.
      destruct Both as [<- [Good Inc]]. apply IH; [intros x J; apply Bs; now right| |exact Inc].
      unfold good_entries. eapply (CheckGuardProof.put_good (fun e => good_needs (snd e))); [|exact Entries].
      cbn [snd]. unfold phis_end_needs. eapply CheckGuardProof.fold_keeps; [|exact Good].
      intros ph acc _ H. destruct ph. now apply good_del. }
  apply Go; [intros b J; now apply in_rev|intros e []|apply incl_refl].
Qed.
End Sources.


Local Transparent limit_covers.

(** The site index identifies the same check that supplied the allocation
    request. Its base and access size match the new limit definition. *)
Local Lemma site_covered f sites gs doms b pre q lo hi r al p post gn :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  In b (fn_blocks f) -> b_insts b = pre ++ Let q A (Check lo hi r al) [p] :: post ->
  nm_find (CheckRenew.site_key (b_label b) (CheckGuardProof.pos pre)) sites = Some gn ->
  limit_covers (single_definitions (edited f sites gs)) p (Tmp gn) lo hi = true.
Proof.
  intros Nd Plan B Ins Site. destruct (proj2 (proj2 Plan) _ _ _ Site)
    as (c & gd & Lab & Idx & J & <- & [Base Size] & Src & _).
  destruct Src as (blk & left & dst & size & rw & aln & v & right & lp & olo & ohi &
    Blk & Is & Label & Pos & _ & _ & _ & _ & _ & _ & Find & Sz & Chain & Fit).
  assert (blk = b) by (apply (CheckGuardProof.same_label b_label (fn_blocks f)); auto;
    [now apply PizlonateProof.nodup_names|congruence]).
  subst blk. assert (E : Let dst A (Check 0 size rw aln) [v] = Let q A (Check lo hi r al) [p]).
  { eapply (CheckGuardProof.prefix_index left pre _ _ right post); [congruence|unfold CheckGuardProof.pos in *; lia]. }
  injection E as -> <- -> -> -> ->. apply guard_base_spec in Find as [Has _].
  assert (K : CheckGuardProof.mentioned f (hc_base c)).
  { unfold once_has in Has. destruct (lookup _ _) as [d|] eqn:Def; [|discriminate].
    apply PizlonateProof.lookup_member,filter_In in Def as [Entry _]. now apply (CheckGuardProof.all_defs_names _ _ _ Entry). }
  unfold limit_covers. rewrite (proj2 (original_lookup_new _ _ _ _ Nd Plan _ J)).
  unfold limit_inst. rewrite term_eqb_refl,Base,Size,Sz,Z.eqb_refl,(lookup_known _ _ _ _ Nd Plan _ K),Has.
  now rewrite (lower_same _ _ _ _ Nd Plan),Chain,Z.eqb_refl.
Qed.

(** ## Reads of limit temporaries *)

(** The validator reserves the second operand of a limit check for a
    temporary defined by a limit instruction. When the input has no
    limits, the evidence walk itself rules out any such check. *)

Local Definition limit_result i :=
  match i with Let n _ (Limit _) _ => [n] | _ => [] end.

Local Lemma limit_members f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  forall n, In n (CheckReuseProof.limit_names (edited f sites gs)) <->
    In n (CheckReuseProof.limit_names f) \/ In n (map ld_name gs).
Proof.
  intros Nd Plan n. pose proof (plan_permutation _ _ _ _ Nd Plan) as Places.
  change (In n (flat_map (fun b => flat_map limit_result (b_insts b))
    (map (rewritten_block sites gs) (fn_blocks f))) <->
    In n (CheckReuseProof.limit_names f) \/ In n (map ld_name gs)).
  rewrite CheckGuardProof.flat_after_map.
  assert (Blocks : forall b, flat_map limit_result (b_insts (rewritten_block sites gs b)) =
    flat_map limit_result (b_insts b) ++ map ld_name (limits_for gs (b_label b))).
  { intro b. unfold rewritten_block. cbn [b_insts]. rewrite flat_map_app.
    rewrite flat_edited by on_shape. f_equal. rewrite CheckGuardProof.flat_after_map.
    generalize (limits_for gs (b_label b)). intro ds. induction ds as [|u ds IH]; [reflexivity|].
    change (ld_name u :: flat_map (fun u => limit_result (limit_inst u)) ds = ld_name u :: map ld_name ds).
    now rewrite IH. }
  change (In n (flat_map (fun b => flat_map limit_result (b_insts (rewritten_block sites gs b))) (fn_blocks f)) <-> In n (flat_map (fun b => flat_map limit_result (b_insts b)) (fn_blocks f)) \/ In n (map ld_name gs)).
  rewrite !in_flat_map.
  split.
  - intros [b [B J]]. rewrite Blocks in J. apply in_app_or in J as [J|J]; [left; eauto|].
    right. apply in_map_iff in J as [u [<- U]]. apply in_map.
    eapply Permutation_in; [exact Places|apply in_flat_map; eauto].
  - intros [[b [B J]]|J].
    + exists b. split; [exact B|rewrite Blocks; apply in_or_app; left; exact J].
    + apply in_map_iff in J as [u [<- U]]. apply (Permutation_in _ (Permutation_sym Places)),in_flat_map in U as [b [B U]].
      exists b. split; [exact B|rewrite Blocks; apply in_or_app; right; now apply in_map].
Qed.

(** The evidence walk can consume a check together with the following access.
    A limit check cannot be that access, so the walk tests its coverage directly. *)
Local Lemma walk_limit_operand s q lo hi r al p u fuel :
  forall ins live out, In (Let q A (CheckLimit lo hi r al) [p;u]) ins ->
  checked_insts s fuel ins live = Some out -> limit_covers (s_once s) p u lo hi = true.
Proof.
  induction fuel as [|fuel IH]; intros [|i tail] live out J Walk; try contradiction; try discriminate.
  cbn [checked_insts] in Walk. destruct (checked_inst_rest s i tail live) as [[rest row]|] eqn:Step; [|discriminate].
  destruct J as [->|J].
  - cbn [checked_inst_rest] in Step. destruct (limit_covers _ _ _ _ _); [reflexivity|discriminate].
  - apply (IH rest row out); [|exact Walk].
    destruct (Doomed.pass_after _ _ _ _ _ _ Step) as [->|(a & -> & Kind)]; [exact J|].
    destruct J as [->|J]; [|exact J].
    destruct Kind as [Raw|[(cr & callee & args & Eq)|[d Eq]]]; [now elim Raw|discriminate|discriminate].
Qed.

Local Lemma original_limit_operand md f doms q k lo hi r al p u :
  no_dups (map b_label (fn_blocks f)) = true -> CheckReuseProof.body_types md f ->
  evidence_pass (stage_sources md f doms) f = true ->
  CheckGuardProof.occurs f (Let q k (CheckLimit lo hi r al) [p;u]) ->
  exists n, u = Tmp n /\ In n (CheckReuseProof.limit_names f).
Proof.
  intros Nd Ty Walk (b & B & J). pose proof (Ty _ _ B J) as T.
  assert (k = A) as -> by (destruct k; try reflexivity;
    cbn [valid_inst op_result_ok class_eqb] in T; rewrite ?andb_false_r in T; discriminate).
  rewrite evidence_pass_exits in Walk. destruct (pass_exits _ f) as [ex|] eqn:E; [|discriminate].
  destruct (pass_fold _ _ _ [] _ E Nd (fun _ _ => eq_refl) b B) as (entries & out & _ & _ & Run).
  pose proof (walk_limit_operand _ _ _ _ _ _ _ _ _ _ _ _ J Run) as Cover.
  unfold limit_covers in Cover. destruct u as [n| |]; try discriminate.
  unfold stage_sources in Cover. destruct (setjmp_func f); [discriminate|]. cbn [s_once] in Cover.
  destruct (lookup n _) as [[| |i]|] eqn:D; try discriminate.
  destruct i as [dst cls o args| | | | | | | | | |]; try discriminate.
  destruct cls; try discriminate. destruct o; try discriminate.
  destruct args as [|[base| |] [|]]; try discriminate.
  repeat rewrite andb_true_iff in Cover. destruct Cover as [[[[Eq _] _] _] _].
  apply term_eqb_eq in Eq. subst dst. exists n. split; [reflexivity|].
  apply CheckReuseProof.once_instruction in D as (blk & Blk & Inst).
  apply in_flat_map. exists blk. split; [exact Blk|]. apply in_flat_map.
  eexists. split; [exact Inst|now left].
Qed.

Local Definition no_limit_use limits ns := negb (existsb (fun n => Validate.mem n limits) ns).

Local Lemma limit_use_cases i :
  (exists q k lo hi r al p u, i = Let q k (CheckLimit lo hi r al) [p;u]) \/
  (forall limits, CheckRenewProof.limit_use limits i = no_limit_use limits (inst_uses i)).
Proof.
  destruct i as [q k o vs| | | | | | | | | |]; try (right; reflexivity).
  destruct o; try (right; reflexivity). destruct vs as [|p [|u [|a vs]]]; try (right; reflexivity).
  left. do 8 eexists. reflexivity.
Qed.

Local Lemma empty_no_limit ns : no_limit_use [] ns = true.
Proof. induction ns; [reflexivity|exact IHns]. Qed.

Local Lemma read_names_ext old new ns :
  (forall n, In n ns -> Validate.mem n new = Validate.mem n old) ->
  no_limit_use new ns = no_limit_use old ns.
Proof.
  unfold no_limit_use. intro E. f_equal. apply eq_true_iff_eq. rewrite !existsb_exists.
  split; intros [n [J M]]; exists n; split; auto; rewrite E in * by exact J; assumption.
Qed.

Local Lemma limit_use_ext old new i :
  (forall n, In n (inst_uses i) -> Validate.mem n new = Validate.mem n old) ->
  CheckRenewProof.limit_use new i = CheckRenewProof.limit_use old i.
Proof.
  intro E. destruct (limit_use_cases i) as [(q & k & lo & hi & r & al & p & u & ->)|Other].
  - unfold CheckRenewProof.limit_use. fold (no_limit_use old (value_temps [p])) (no_limit_use new (value_temps [p])).
    f_equal.
    + apply read_names_ext. intros n J. apply E. apply CheckReuseProof.temps_operand in J.
      apply CheckReuseProof.temps_operand. cbn [In] in J |- *. tauto.
    + destruct u as [n| |]; try reflexivity. apply E,CheckReuseProof.temps_operand. right; now left.
  - rewrite !Other. now apply read_names_ext.
Qed.

Local Definition block_limit_reads limits b :=
  forallb (CheckRenewProof.limit_use limits) (b_insts b) &&
  no_limit_use limits (jump_uses (b_jump b)) &&
  forallb (fun ph => match ph with Phi _ _ ps => no_limit_use limits (value_temps (map snd ps)) end) (b_phis b).

Local Lemma all_input_reads md f doms :
  no_dups (map b_label (fn_blocks f)) = true -> CheckReuseProof.body_types md f ->
  evidence_pass (stage_sources md f doms) f = true -> limit_reads f = true ->
  forall b, In b (fn_blocks f) -> block_limit_reads (CheckReuseProof.limit_names f) b = true.
Proof.
  intros Nd Ty Walk Lim b B. unfold limit_reads in Lim. fold (CheckReuseProof.limit_names f) in Lim.
  destruct (CheckReuseProof.limit_names f) as [|n ns] eqn:Names.
  - unfold block_limit_reads. rewrite empty_no_limit. apply andb_true_iff. split.
    + rewrite andb_true_r. apply forallb_forall. intros i J. destruct (limit_use_cases i)
        as [(q & k & lo & hi & r & al & p & u & ->)|Other]; [|rewrite Other; apply empty_no_limit].
      destruct (original_limit_operand md f doms q k lo hi r al p u Nd Ty Walk
        (ex_intro _ b (conj B J))) as (x & _ & X). rewrite Names in X. contradiction.
    + apply forallb_forall. intros [d k ps] _. apply empty_no_limit.
  - exact (proj1 (forallb_forall (block_limit_reads (n::ns)) _) Lim b B).
Qed.

(** Freshness protects the input’s operands from acquiring a new meaning.
    The inserted limit reads a pointer, whose class excludes every existing
    limit name, and the rewritten check reads the new limit in its second slot. *)
Local Lemma good_limit_reads md f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  temp_classes_ok (temp_defs f) = true -> CheckReuseProof.body_types md f ->
  evidence_pass (stage_sources md f doms) f = true ->
  limit_reads f = true -> limit_reads (edited f sites gs) = true.
Proof.
  intros Nd Plan TC Ty Walk Lim.
  set (old := CheckReuseProof.limit_names f).
  set (new := CheckReuseProof.limit_names (edited f sites gs)).
  pose proof (limit_members _ _ _ _ Nd Plan) as Members. fold old new in Members.
  assert (Kept : forall n, CheckGuardProof.mentioned f n -> Validate.mem n new = Validate.mem n old).
  { intros n K. apply eq_true_iff_eq. rewrite !mem_in,Members. split; [|auto].
    intros [J|J]; [exact J|]. apply in_map_iff in J as [u [<- J]].
    pose proof (fresh_in_plan _ _ _ _ Plan u J). unfold CheckGuardProof.mentioned in K. congruence. }
  assert (Added : forall u, In u gs -> Validate.mem (ld_name u) new = true)
    by (intros; apply mem_in,Members; right; now apply in_map).
  assert (Base : forall u, In u gs -> Validate.mem (ld_base u) new = false).
  { intros u J. destruct (proj1 (proj2 Plan) _ J) as [_ [_ [c [Eq [Src _]]]]]. rewrite Eq.
    pose proof (valid_base _ _ _ _ Ty Src) as T. unfold valid_use in T.
    destruct (lookup _ _) as [k|] eqn:F; [|discriminate]. destruct k; try discriminate.
    apply PizlonateProof.lookup_member in F.
    assert (Known : CheckGuardProof.mentioned f (hc_base c)).
    { pose proof (in_map fst _ _ F) as D. rewrite <- CheckReuseProof.definition_keys in D.
      apply in_map_iff in D as [[n d] [Eqn D]]. cbn [fst] in Eqn. subst n.
      exact (CheckGuardProof.all_defs_names _ _ _ D). }
    rewrite Kept by exact Known. apply not_true_is_false. rewrite mem_in. intro L0.
    apply (CheckReuseProof.limit_class md f _ Ty) in L0. apply PizlonateProof.classes_agree in TC.
    discriminate (TC _ _ _ F L0). }
  change (match new with [] => true | _ => forallb (block_limit_reads new) (fn_blocks (edited f sites gs)) end = true).
  destruct new as [|n ns] eqn:N; [reflexivity|].
  change (forallb (block_limit_reads (n::ns)) (map (rewritten_block sites gs) (fn_blocks f)) = true).
  apply forallb_forall. intros t J. apply in_map_iff in J as [b [<- B]].
  pose proof (all_input_reads md f doms Nd Ty Walk Lim b B) as Input. fold old in Input.
  unfold block_limit_reads in Input |- *. repeat rewrite andb_true_iff in Input |- *.
  destruct Input as [[Body Jump] Ph]. repeat split.
  - apply forallb_forall. intros i J. apply in_split in J as [pre [post E]].
    destruct (output_at _ _ _ _ _ _ E) as [(left & orig & right & Ins & Sz & ->)|(u & U & -> & _)].
    + assert (Here : In orig (b_insts b)) by (rewrite Ins; apply in_or_app; right; now left).
      pose proof (proj1 (forallb_forall _ _) Body orig Here) as Read.
      assert (KeepRead : CheckRenewProof.limit_use (n::ns) orig = true).
      { rewrite (limit_use_ext old); [exact Read|]. intros x X. apply Kept.
        eapply all_func_names_set_inst; [exact B|exact Here|now right]. }
      destruct (edit_cases sites (b_label b) (CheckGuardProof.pos left) orig)
        as [->|(q & lo & hi & r & al & p & gn & -> & Hit & ->)]; [exact KeepRead|].
      destruct (proj2 (proj2 Plan) _ _ _ Hit) as (c & u & _ & _ & U & <- & _).
      change (no_limit_use (n::ns) (value_temps [p]) && Validate.mem (ld_name u) (n::ns) = true).
      now rewrite Added,andb_true_r by exact U.
    + apply filter_In in U as [U _]. cbn [CheckRenewProof.limit_use limit_inst inst_uses value_temps flat_map app existsb].
      now rewrite Base by exact U.
  - change (no_limit_use (n::ns) (jump_uses (b_jump b)) = true).
    rewrite (read_names_ext old); [exact Jump|]. intros x X. apply Kept. eapply all_func_names_set_jump; eassumption.
  - apply forallb_forall. intros [d k ps] J. rewrite (read_names_ext old).
    + exact (proj1 (forallb_forall _ _) Ph _ J).
    + intros x X. apply Kept. eapply all_func_names_set_phi; [exact B|exact J|now right].
Qed.

Local Opaque limit_covers.

(** ## Live evidence *)

(** The forward pass propagates facts about proof names and pointers.
    Every fact that survives an original instruction mentions only names
    from the input. A fresh limit therefore leaves those facts intact. *)

Local Definition valid_edit f s i t :=
  CheckGuardProof.occurs f i /\ (i = t \/ exists q lo hi r al p g,
    i = Let q A (Check lo hi r al) [p] /\ t = Let q A (CheckLimit lo hi r al) [p;Tmp g] /\
    limit_covers (s_once s) p (Tmp g) lo hi = true).

Local Lemma scan_edits f sites gs doms b s :
  s_once s = single_definitions (edited f sites gs) ->
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  In b (fn_blocks f) ->
  Forall2 (valid_edit f s) (b_insts b) (limited_insts sites (b_label b) 0 (b_insts b)).
Proof.
  intros Once Nd Plan B.
  assert (Scan : forall xs pre, b_insts b = pre ++ xs ->
    Forall2 (valid_edit f s) xs (limited_insts sites (b_label b) (CheckGuardProof.pos pre) xs)).
  { induction xs as [|i xs IH]; intros pre E; [constructor|].
    change (limited_insts sites (b_label b) (CheckGuardProof.pos pre) (i::xs)) with
      (edit_inst sites (b_label b) (CheckGuardProof.pos pre) i :: limited_insts sites (b_label b) (CheckGuardProof.pos pre+1) xs).
    constructor.
    - split; [exists b; split; [exact B|rewrite E; apply in_or_app; right; now left]|].
      destruct (edit_cases sites (b_label b) (CheckGuardProof.pos pre) i) as [Eq|(q & lo & hi & r & al & p & gn & -> & Hit & Eq)].
      + left. symmetry. exact Eq.
      + right. exists q,lo,hi,r,al,p,gn. repeat split; auto. rewrite Once.
        eapply site_covered; eassumption.
    - replace (CheckGuardProof.pos pre+1) with (CheckGuardProof.pos (pre++[i])) by (unfold CheckGuardProof.pos; rewrite length_app; cbn [length]; lia).
      apply IH. now rewrite <- app_assoc. }
  exact (Scan (b_insts b) [] eq_refl).
Qed.

Local Lemma ordinary_edit f s i t : valid_edit f s i t -> CheckReuseProof.form i = CheckReuseProof.Ordinary -> t = i.
Proof. intros [_ [<-|(? & ? & ? & ? & ? & ? & ? & -> & _)]]; [reflexivity|discriminate]. Qed.

Local Lemma bounds_known f i fa how : CheckGuardProof.occurs f i -> CheckReuseProof.form i = CheckReuseProof.Bounds fa how ->
  CheckGuardProof.good_fact f fa /\ match how with CheckReuseProof.GuardedBy g | CheckReuseProof.LimitedBy g => CheckGuardProof.known_value f g | _ => True end.
Proof.
  intro Occ. destruct i as [q k o vs| | | | | | | | | |]; try discriminate.
  pose proof (CheckGuardProof.let_mentioned _ _ _ _ _ Occ) as [Q Args].
  destruct k; try discriminate. all: destruct o; try discriminate.
  all: destruct vs as [|v1 [|v2 [|v3 [|v4 vs]]]]; try discriminate;
    intro E; injection E as <- <-; unfold CheckGuardProof.good_fact; cbn [f_q f_p]; repeat split; auto;
    apply Args; cbn [In]; auto.
Qed.

Section EvidenceTransfer.
Variables (f : func) (sites : nmap name) (gs : list limit_desc) (doms : nmap (Z*Z)) (s0 s1 : src).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites gs.
Hypothesis Old : s_once s0 = single_definitions f.
Hypothesis New : s_once s1 = single_definitions (edited f sites gs).
Hypothesis Ren : s_renews s1 = s_renews s0.
Hypothesis Get : s_getters s1 = s_getters s0.
Hypothesis Ahead : incl (s_ahead s0) (s_ahead s1).

Local Lemma allowed_same i : CheckGuardProof.occurs f i -> CheckReuseProof.allowed s1 (CheckReuseProof.form i) =
                                           CheckReuseProof.allowed s0 (CheckReuseProof.form i).
Proof.
  intro Occ. destruct (CheckReuseProof.form i) as [| |fa how| |] eqn:F; try (cbn [CheckReuseProof.allowed]; same_term).
  destruct (bounds_known _ _ _ _ Occ F) as [[Q P0] K].
  destruct how as [|v|bd v|vl vh|v|v]; unfold CheckReuseProof.allowed,CheckReuseProof.justified; rewrite ?Ren,?Old,?New;
    try same_term.
  all: try (destruct v as [n| |]; try same_term; destruct (lookup n (s_renews s0)) as [[[[base lo] hi] al]|];
    try same_term; rewrite (distance_same _ _ _ _ Nd Plan _ _ P0); reflexivity).
  all: first [apply (renewable_same _ _ _ _ Nd Plan); exact P0
    |apply (guard_same _ _ _ _ Nd Plan); exact K|apply (limit_same _ _ _ _ Nd Plan); exact K].
Qed.

Local Lemma generic_forward i a b fs rest live :
  pass_special i = false -> CheckGuardProof.good_live f fs -> checked_inst_rest s0 i a fs = Some (rest,live) ->
  rest = a /\ CheckGuardProof.good_live f live /\ checked_inst_rest s1 i b fs = Some (b,live).
Proof.
  intros N G. rewrite !checked_inst_rest_generic by exact N. intro E.
  destruct (generic_rest_shape _ _ _ _ _ _ E) as [-> [Shape _]].
  split; [reflexivity|]. split.
  - destruct Shape as [->|(d & _ & _ & ->)]; auto using CheckGuardProof.good_after,CheckGuardProof.good_kill.
  - unfold generic_rest in E |- *. rewrite Get,New. rewrite Old in E.
    destruct (raw_access i) as [[[[q ty] off] r]|].
    + destruct (fact_of q fs) as [fa|]; [rewrite (covered_same _ _ _ _ Nd Plan) by (intros; now apply G)|].
      all: match type of E with (if ?ok then _ else _) = _ => destruct ok end; congruence.
    + match type of E with (if ?ok then _ else _) = _ => destruct ok end; congruence.
Qed.

Local Lemma good_added i acc fs : CheckGuardProof.occurs f i -> CheckGuardProof.good_live f fs ->
  CheckGuardProof.good_live f (CheckReuseProof.added (CheckReuseProof.form i) acc fs).
Proof.
  intros Occ G. destruct (CheckReuseProof.form i) as [| |fa how| |] eqn:K; try (intros x []; fail).
  - apply CheckGuardProof.good_after,CheckGuardProof.good_cons; [exact (proj1 (bounds_known _ _ _ _ Occ K))|now apply CheckGuardProof.good_kill].
  - apply CheckGuardProof.good_after. now apply CheckGuardProof.good_kill.
Qed.

Variable md : module.
Hypothesis Ty : CheckReuseProof.body_types md f.

Local Lemma forward_step i t xs ys extras fs rest live :
  valid_edit f s1 i t -> Forall2 (valid_edit f s1) xs ys -> CheckGuardProof.good_live f fs ->
  checked_inst_rest s0 i xs fs = Some (rest,live) ->
  exists zs, (length zs <= length ys)%nat /\ Forall2 (valid_edit f s1) rest zs /\ CheckGuardProof.good_live f live /\
    checked_inst_rest s1 t (ys++extras) fs = Some (zs++extras,live).
Proof.
  intros [Occ Edit] R G Step. destruct Edit as [<-|(q & lo & hi & r & al & p & gn & -> & -> & Cover)].
  - destruct (CheckReuseProof.form_split i) as [O|[Sched|[N A0]]].
    + destruct (generic_forward i xs (ys++extras) fs rest live (CheckReuseProof.ordinary_generic _ O) G Step)
        as [-> [Good Eq]]. exists ys. auto.
    + destruct Occ as [b [B I0]]. destruct (CheckGuardProof.scheduled_args _ _ i (Ty _ _ B I0) Sched)
        as (q & lo & hi & r & al & ahi & p & ->).
      cbn [checked_inst_rest] in Step |- *. destruct (Validate.mem q (s_ahead s0)) eqn:M; [|discriminate].
      apply mem_in in M. assert (M' : Validate.mem q (s_ahead s1) = true) by (apply mem_in,Ahead,M).
      rewrite M'. cbn [negb] in Step |- *. inversion R as [|acc t xs' ys' EditAcc Tail]; subst; [discriminate|].
      destruct (proof_use acc q lo ahi r al && ahead_transparent acc) eqn:Follow; [|discriminate].
      pose proof (proj1 (andb_true_iff _ _) Follow) as [Use _].
      assert (Fm : CheckReuseProof.form acc = CheckReuseProof.Ordinary).
      { apply (CheckReuseProof.following_form (CheckReuseProof.Bounds (mkFact q p lo ahi r al) CheckReuseProof.Immediate)). exact Use. }
      rewrite (ordinary_edit _ _ _ _ EditAcc Fm). injection Step as <- <-. exists ys'. split; [cbn [length]; lia|]. split; [exact Tail|].
      split; [|cbn [app]; now rewrite Follow]. unfold after_check. apply CheckGuardProof.good_after,CheckGuardProof.good_cons; [|now apply CheckGuardProof.good_after].
      destruct (CheckGuardProof.let_mentioned _ _ _ _ _ (ex_intro _ _ (conj B I0))) as [Q Args].
      split; [exact Q|apply Args; now left].
    + rewrite (CheckReuseProof.form_pair _ _ _ _ N A0) in Step. rewrite (CheckReuseProof.form_pair _ _ _ _ N A0).
      unfold CheckReuseProof.paired_rest in Step |- *. inversion R as [|acc t xs' ys' EditAcc Tail]; subst; [discriminate|].
      destruct (CheckReuseProof.allowed s0 (CheckReuseProof.form i) && CheckReuseProof.following (CheckReuseProof.form i) acc) eqn:Check; [|discriminate].
      injection Step as <- <-. exists ys'. split; [cbn [length]; lia|]. split; [exact Tail|]. split; [now apply good_added|].
      rewrite (ordinary_edit _ _ _ _ EditAcc (CheckReuseProof.following_form _ _ (proj2 (proj1 (andb_true_iff _ _) Check)))).
      cbn [app]. now rewrite (allowed_same _ Occ),Check.
  - cbn [checked_inst_rest negb] in Step |- *. rewrite Cover. cbn [negb].
    inversion R as [|acc t xs' ys' EditAcc Tail]; subst; [discriminate|].
    destruct (proof_use acc q lo hi r al) eqn:Use; [|discriminate]. injection Step as <- <-.
    assert (Fm : CheckReuseProof.form acc = CheckReuseProof.Ordinary).
    { apply (CheckReuseProof.following_form (CheckReuseProof.Bounds (mkFact q p lo hi r al) CheckReuseProof.Immediate)). exact Use. }
    rewrite (ordinary_edit _ _ _ _ EditAcc Fm). exists ys'. split; [cbn [length]; lia|]. split; [exact Tail|].
    split; [|cbn [app]; rewrite Use; reflexivity]. unfold after_check. apply CheckGuardProof.good_after,CheckGuardProof.good_cons; [|now apply CheckGuardProof.good_after].
    destruct (CheckGuardProof.let_mentioned _ _ _ _ _ Occ) as [Q Args]. split; [exact Q|apply Args; now left].
Qed.

Local Lemma fresh_kill gd fs : In gd gs -> CheckGuardProof.good_live f fs -> kill (ld_name gd) fs = fs.
Proof.
  intros J G. unfold kill. apply forallb_filter_id,forallb_forall. intros fa H.
  destruct (G _ H) as [Q P0]. pose proof (fresh_in_plan _ _ _ _ Plan _ J) as Fresh.
  apply negb_true_iff,orb_false_iff. split.
  - apply name_eqb_false. intro E. unfold CheckGuardProof.mentioned in Q. congruence.
  - destruct (f_p fa) as [n| |]; try reflexivity. apply name_eqb_false. intro E. subst n.
    change (CheckGuardProof.mentioned f (ld_name gd)) in P0. unfold CheckGuardProof.mentioned in P0. congruence.
Qed.

Local Lemma limit_suffix_checks ds fs : incl ds gs -> CheckGuardProof.good_live f fs -> forall fuel,
  (length ds <= fuel)%nat -> checked_insts s1 fuel (map limit_inst ds) fs = Some fs.
Proof.
  intros Sub G. induction ds as [|gd ds IH]; intros [|fuel] Len; cbn [length] in Len; try lia; try reflexivity.
  cbn [map checked_insts checked_inst_rest limit_inst raw_access evidence_after evidence_preserving inst_def_first fst snd].
  change (checked_insts s1 fuel (map limit_inst ds) (kill (ld_name gd) fs) = Some fs). rewrite (fresh_kill _ _ (Sub _ (or_introl eq_refl)) G). apply IH; [intros x J; apply Sub; now right|lia].
Qed.

Local Lemma forward_list fuel xs ys ds fs live : Forall2 (valid_edit f s1) xs ys ->
  incl ds gs -> CheckGuardProof.good_live f fs -> checked_insts s0 fuel xs fs = Some live ->
  CheckGuardProof.good_live f live /\ forall budget, (length ys + length ds <= budget)%nat ->
    checked_insts s1 budget (ys++map limit_inst ds) fs = Some live.
Proof.
  revert xs ys fs. induction fuel as [|fuel IH]; intros xs ys fs R Sub G Run;
    destruct R as [|i t xs ys Edit Tail]; try discriminate;
    try solve [injection Run as <-; split; [exact G|intros budget Len; now apply limit_suffix_checks]].
  cbn [checked_insts] in Run. destruct (checked_inst_rest s0 i xs fs) as [[rest row]|] eqn:Step; [|discriminate].
  destruct (forward_step i t xs ys (map limit_inst ds) fs rest row Edit Tail G Step) as [zs [Size [R [Good Out]]]].
  destruct (IH _ _ _ R Sub Good Run) as [Done More]. split; [exact Done|].
  intros [|budget] Len; cbn [length] in Len; [lia|]. cbn [app checked_insts]. rewrite Out. apply More.
  lia.
Qed.
End EvidenceTransfer.


Local Lemma entry_same f sites gs exits b :
  entry_live (edited f sites gs) exits (rewritten_block sites gs b) = entry_live f exits b.
Proof. unfold entry_live,incoming. change (fn_blocks (edited f sites gs)) with
  (map (rewritten_block sites gs) (fn_blocks f)). now rewrite CheckGuardProof.flat_after_map.
Qed.

Local Lemma evidence_valid md f sites gs doms : no_dups (map b_label (fn_blocks f)) = true ->
  plan_for f doms sites gs -> setjmp_func f = false -> CheckReuseProof.body_types md f ->
  let out := edited f sites gs in evidence_pass (stage_sources md f doms) f = true ->
  evidence_pass (stage_sources (hoist_checks_module md) out doms) out = true.
Proof.
  intros Nd Plan Sj Ty out. set (s0 := stage_sources md f doms).
  set (s1 := stage_sources (hoist_checks_module md) out doms).
  assert (Facts : s_once s0 = single_definitions f /\ s_once s1 = single_definitions out /\
    s_renews s1 = s_renews s0 /\ s_getters s1 = s_getters s0 /\ incl (s_ahead s0) (s_ahead s1)).
  { unfold s0,s1,stage_sources,out. rewrite edited_setjmp,Sj. cbn [s_once s_renews s_getters s_ahead].
    repeat split; [apply (renews_same _ _ _ _ Nd Plan)|apply (getters_same _ _ _ _ _ Nd Plan)|apply (ahead_more _ _ _ _ Nd Plan)]. }
  destruct Facts as (Old & New & Ren & Get & Ahead).
  rewrite !evidence_pass_exits. destruct (pass_exits s0 f) as [result|] eqn:Input; [|discriminate].
  intros _. enough (Output : pass_exits s1 out = Some result) by now rewrite Output.
  unfold pass_exits in Input |- *. change (fn_blocks out) with (map (rewritten_block sites gs) (fn_blocks f)).
  assert (Go : forall bs, incl bs (fn_blocks f) -> forall exits,
    (forall e, In e exits -> CheckGuardProof.good_live f (snd e)) ->
    fold_left (pass_block s0 f) bs (Some exits) = Some result ->
    fold_left (pass_block s1 out) (map (rewritten_block sites gs) bs) (Some exits) = Some result).
  { induction bs as [|b bs IH]; intros Sub exits G Run; [exact Run|].
    cbn [map fold_left] in Run |- *. rewrite pass_block_some in Run. rewrite pass_block_some.
    destruct (checked_insts s0 _ _ _) as [live|] eqn:Walk; [|now rewrite pass_fold_none in Run].
    assert (B : In b (fn_blocks f)) by (apply Sub; now left).
    pose proof (scan_edits _ _ _ _ _ _ New Nd Plan B) as Rows.
    set (ds := limits_for gs (b_label b)).
    assert (D : incl ds gs) by (intros gd J; now apply filter_In in J as [J _]).
    destruct (forward_list _ _ _ _ _ _ Nd Plan Old New Ren Get Ahead _ Ty _ _ _ ds _ _ Rows D
      (CheckGuardProof.entry_good f exits b G) Walk) as [Good OK].
    unfold out at 2. rewrite entry_same. unfold rewritten_block at 2 3. cbn [b_insts]. fold ds.
    rewrite OK by (rewrite length_app,length_map; lia).
    apply IH; [intros x J; apply Sub; now right| |exact Run].
    eapply (CheckGuardProof.put_good (fun e => CheckGuardProof.good_live f (snd e))); assumption. }
  apply Go; [apply incl_refl|intros e []|exact Input].
Qed.


(** ## Validation of the module *)

(** Each transformed function retains its block labels, edges and signature.
    The validator can therefore reuse its original dominator intervals
    and resolve calls against the same signatures throughout the module. *)

Local Lemma empty_edit f : edited f nm_empty [] = f.
Proof.
  assert (Empty : forall l j ins, limited_insts nm_empty l j ins = ins).
  { intros l j ins. revert j. induction ins as [|i ins IH]; intros j; [reflexivity|].
    cbn [limited_insts]. now rewrite nm_find_empty,IH. }
  unfold edited,CheckGuardProof.with_blocks. rewrite CheckGuardProof.map_id_ext by
    (intros b _; unfold rewritten_block; rewrite Empty; cbn [limits_for filter map];
     rewrite app_nil_r; now destruct b). now destruct f.
Qed.

Local Lemma stage_valid md f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  (setjmp_func f = true -> edited f sites gs = f) ->
  temp_classes_ok (temp_defs f) = true -> CheckReuseProof.body_types md f ->
  stage_func md f doms = true -> stage_func (hoist_checks_module md) (edited f sites gs) doms = true.
Proof.
  intros Nd Plan Skip TC Ty. unfold stage_func. rewrite !andb_true_iff.
  intros [[Walk Lim] Poll]. repeat split.
  - destruct (setjmp_func f) eqn:Sj.
    + rewrite (Skip eq_refl). unfold stage_sources in Walk |- *. now rewrite Sj in Walk |- *.
    + eapply evidence_valid; eassumption.
  - eapply good_limit_reads; eassumption.
  - unfold polls_every_cycle. change (fn_blocks (edited f sites gs)) with
      (map (rewritten_block sites gs) (fn_blocks f)). unfold polls_every_cycle in Poll. rewrite !map_map in Poll. rewrite !map_map. exact Poll.
Qed.

Local Lemma edited_valid_func md f sites gs doms :
  block_intervals (fn_blocks f) = Some doms -> plan_for f doms sites gs ->
  (setjmp_func f = true -> edited f sites gs = f) ->
  valid_func md f = true -> valid_func (hoist_checks_module md) (edited f sites gs) = true.
Proof.
  intros BD Plan Skip. set (out := edited f sites gs).
  assert (Blocks : fn_blocks out = map (rewritten_block sites gs) (fn_blocks f)) by reflexivity.
  assert (Dom : block_intervals (fn_blocks out) = Some doms)
    by (rewrite Blocks; unfold block_intervals in BD |- *; now rewrite cfg_edited).
  assert (Labels : map b_label (fn_blocks out) = map b_label (fn_blocks f))
    by (rewrite Blocks,map_map; reflexivity).
  assert (Entry : forall l, existsb (fun b => Validate.mem l (succ_labels (b_jump b))) (fn_blocks out) =
    existsb (fun b => Validate.mem l (succ_labels (b_jump b))) (fn_blocks f))
    by (intro l; rewrite Blocks; apply CheckGuardProof.exists_map_blocks; reflexivity).
  unfold valid_func. rewrite module_checked_same,Labels.
  change (fn_linkage out) with (fn_linkage f). change (fn_ret out) with (fn_ret f).
  assert (Ext : extended_crosses out = extended_crosses f) by apply edited_extended.
  assert (Cls : proof_class_defs out = proof_class_defs f) by apply edited_proof_classes. rewrite Ext,Cls.
  destruct (fn_blocks f) as [|entry bs] eqn:Bs; [discriminate|].
  destruct (fn_blocks out) as [|t ts] eqn:Ts; [discriminate Blocks|].
  injection Blocks as Eq Rest. subst t. change (b_label (rewritten_block sites gs entry)) with (b_label entry).
  rewrite BD,Dom,Entry. rewrite <- Bs,<- Ts. rewrite !andb_true_iff.
  rewrite <- Bs in BD.
  intros [[[[[[[[[[[SSA Link] Ret] Ex] Nd] TC] Ent] Pc] D] Loc] Bl] Stage].
  repeat split; try assumption.
  - apply fresh_temps_spec. eapply Permutation_NoDup.
    + apply Permutation_map. symmetry. exact (class_permutation _ _ _ _ Nd Plan).
    + rewrite map_app, map_map. apply NoDup_app; [now apply fresh_temps_spec|exact (proj1 Plan)|].
      intros n Old New. rewrite <- CheckReuseProof.definition_keys in Old.
      apply in_map_iff in New as (gd & <- & J).
      apply in_map_iff in Old as ([x d] & E & K). cbn in E. subst x.
      pose proof (CheckGuardProof.all_defs_names _ _ _ K). pose proof (fresh_in_plan _ _ _ _ Plan gd J). congruence.
  - exact (proj1 (classes_plan _ _ _ _ Nd Plan TC)).
  - eapply definitions_still_dominate; eassumption.
  - now apply locals_still_valid.
  - exact (new_blocks_valid _ _ _ _ _ Nd Plan TC Bl).
  - apply orb_true_iff in Stage as [N|V]; apply orb_true_iff; [now left|right].
    eapply stage_valid; try eassumption. exact (CheckReuseProof.block_input_types _ _ Bl).
Qed.

Local Lemma hoist_valid_func md f : valid_func md f = true ->
  valid_func (hoist_checks_module md) (hoist_checks_func f) = true.
Proof.
  intro V. destruct (function_plan f) as [E|(doms & sites & gs & BD & Nd & Sj & Plan & ->)].
  - rewrite E. destruct (block_intervals (fn_blocks f)) as [doms|] eqn:BD.
    + rewrite <- (empty_edit f) at 1. eapply edited_valid_func; [exact BD| |intros _; apply empty_edit|exact V].
      split; [constructor|]. split; [intros gd []|intros l j gn H; now rewrite nm_find_empty in H].
    + unfold valid_func in V. destruct (fn_blocks f); [discriminate|now rewrite BD in V].
  - eapply edited_valid_func; [exact BD|exact Plan|congruence|exact V].
Qed.

(** Every module that the validator accepts remains valid after limit hoisting. *)
Theorem hoist_checks_preserves_valid : forall md,
  Validate.valid md = Some true -> Validate.valid (hoist_checks_module md) = Some true.
Proof.
  intros md. unfold Validate.valid.
  match goal with |- context [existsb ?p (hoist_checks_module md)] =>
    assert (E : existsb p (hoist_checks_module md) = existsb p md)
      by (apply CheckGuardProof.exists_map_blocks; intros [f| | |] _; reflexivity); rewrite E end.
  destruct (existsb _ md); [discriminate|]. intros H. injection H as H. f_equal.
  unfold valid_items in H |- *. rewrite module_names_same. apply andb_true_iff in H as [Names V].
  apply andb_true_iff. split; [exact Names|]. rewrite forallb_forall in V |- *.
  intros t J. apply in_map_iff in J as [it [<- J]]. specialize (V _ J).
  destruct it as [f| | |]; cbn [hoist_checks_item]; [now apply hoist_valid_func|reflexivity|now rewrite data_same|now rewrite alias_same].
Qed.


(** ## Runtime soundness *)

(** The runtime soundness theorem rules out an [[unchecked]] outcome for
    every module that the validator accepts. The hoist pass preserves
    that premise both on its own and after reuse and renewal. *)

Module CheckHoistSound (R : Runtime).

  Module PS := PizlonateSound R.

  (** A reachable configuration of a valid module after hoisting cannot take an unchecked step. *)
  Theorem valid_hoist_checks_no_unchecked : forall md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true ->
    ge_module ge = hoist_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (hoist_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros md ge f xs fr m fuel s0 c s w V.
    exact (PS.valid_module_no_unchecked ge (hoist_checks_module md) f xs fr m fuel s0 c s w
      (hoist_checks_preserves_valid _ V)).
  Qed.

  (** Limit hoisting preserves the runtime guarantee for modules produced by pizlonation. *)
  Theorem pizlonate_hoist_checks_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = hoist_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (hoist_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros m_in m_out md ge f xs fr m fuel s0 c s w Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as [out [Decode V]].
    rewrite Dec in Decode. injection Decode as <-.
    exact (valid_hoist_checks_no_unchecked md ge f xs fr m fuel s0 c s w V).
  Qed.

  (** Plain reuse and zero-distance renewal preserve the premises needed by the final hoist pass. *)
  Theorem pizlonate_hoist_pipeline_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    let md' := hoist_checks_module (CheckRenew.renew_checks_module CheckRenew.RNZero
      (CheckReuse.reuse_checks_module CheckReuse.RPlain md)) in
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = md' -> ge_free ge = R.free -> In (IFunc f) md' ->
    call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros m_in m_out md ge f xs fr m fuel s0 c s w md' Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as [out [Decode V]].
    rewrite Dec in Decode. injection Decode as <-.
    apply (PS.valid_module_no_unchecked ge md').
    apply hoist_checks_preserves_valid,CheckRenewProof.renew_checks_preserves_valid.
    - apply CheckReuseProof.reuse_checks_preserves_valid; [exact V|].
      exact (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Input Run Dec).
    - apply CheckRenewProof.unstaged_implies_no_renew_readers,CheckRenewProof.reuse_checks_preserves_unstaged.
      exact (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Dec).
  Qed.
End CheckHoistSound.

Module InterpCheckHoistSound := CheckHoistSound InterpRuntime.

(** The interpreter excludes unchecked outcomes when it runs a valid module after hoisting. *)
Corollary interp_hoist_checks_no_unchecked : forall md globals f xs fr m fuel s0 c s w,
  let md' := hoist_checks_module md in
  let ge := mkGenv md' globals InterpRuntime.free in
  Validate.valid md = Some true -> In (IFunc f) md' -> call_frame f xs = Some fr ->
  InterpRuntime.ready s0 m ->
  InterpCheckHoistSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros md globals f xs fr m fuel s0 c s w md' ge V.
  exact (InterpCheckHoistSound.valid_hoist_checks_no_unchecked md ge f xs fr m fuel s0 c s w V eq_refl eq_refl).
Qed.

(** The interpreter excludes unchecked outcomes after pizlonation and limit hoisting. *)
Corollary interp_pizlonate_hoist_checks_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := hoist_checks_module md in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckHoistSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpCheckHoistSound.pizlonate_hoist_checks_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** The same interpreter guarantee holds when reuse and renewal precede limit hoisting. *)
Corollary interp_pizlonate_hoist_pipeline_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := hoist_checks_module (CheckRenew.renew_checks_module CheckRenew.RNZero
    (CheckReuse.reuse_checks_module CheckReuse.RPlain md)) in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckHoistSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpCheckHoistSound.pizlonate_hoist_pipeline_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** The example loop loads a word through the pointer computed in its body.
    The entry block supplies the limit for that load on every iteration. *)
Example example_hoist_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_hoist_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_hoist_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckHoistSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  destruct example_hoist_checks as [Eq [_ [V _]]].
  assert (Output : md = hoist_checks_module [IFunc example_hoist_input]) by
    (unfold md,hoist_checks_module; cbn [map hoist_checks_item]; now rewrite Eq).
  apply (InterpCheckHoistSound.valid_hoist_checks_no_unchecked [IFunc example_hoist_input]);
    [exact V|exact Output|reflexivity|rewrite <- Output; now left].
Qed.
