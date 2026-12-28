(** A range guard tests a loop's pointer bounds before control enters the
    loop. The instructions inside the loop read its result through a fresh
    [[temporary]]. The proofs below relate those reads to their definitions
    and to the bounds of the original checks. *)

From Stdlib Require Import String ZArith List Bool Lia Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Validate ValidFast Dominance
  Values Memory Runtime Ops Semantics Machine Transport Evidence Walk Invariant.
From Backend Require Import Order CheckGuard PizlonateSoundness.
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

(** ## Fresh temporary names *)

(** Each allocation checks its proposed name against every definition and
    use in the input function. Later allocations also exclude the names
    that earlier allocations chose. *)

(** A successful allocation returns a name absent from the supplied name set. *)
Lemma fresh_prefixed_name_fresh : forall prefix names fuel k cand next,
  fresh_prefixed_name prefix names fuel k = Some (cand, next) ->
  nm_mem cand names = false.
Proof.
  intros prefix names fuel. induction fuel as [|fuel IH]; intros k cand next H;
    cbn [fresh_prefixed_name] in H; [discriminate|].
  destruct (nm_mem _ names) eqn:E; [eapply IH; exact H|].
  injection H as <- <-. exact E.
Qed.

(** The generator chooses an atom. The runtime keeps its
    internal state under compound names, so this definition
    passes the same name check as an input temporary. *)
Lemma fresh_prefixed_name_allowed : forall prefix names fuel k cand next,
  fresh_prefixed_name prefix names fuel k = Some (cand, next) ->
  allowed_temp cand = true.
Proof.
  intros prefix names fuel. induction fuel as [|fuel IH]; intros k cand next H;
    cbn [fresh_prefixed_name] in H; [discriminate|].
  destruct (nm_mem _ names); [eapply IH; exact H|].
  injection H as <- <-. reflexivity.
Qed.

Local Lemma names_fold_mem : forall ns (m : nmap unit) n,
  nm_mem n (fold_left (fun acc k => nm_add k tt acc) ns m) = true <->
  In n ns \/ nm_mem n m = true.
Proof.
  induction ns as [|k ns IH]; intros m n; cbn [In fold_left]; [tauto|].
  rewrite IH, nm_mem_add_iff. intuition congruence.
Qed.

(** The name set contains exactly the entries in the list collected from the function. *)
Lemma all_func_names_set_spec : forall f n,
  nm_mem n (all_func_names_set f) = true <-> In n (all_func_names f).
Proof.
  intros. unfold all_func_names_set. rewrite names_fold_mem, nm_mem_empty.
  intuition discriminate.
Qed.

(** The name set includes each formal parameter. *)
Lemma all_func_names_set_param : forall f k n,
  In (k,n) (fn_params f) -> nm_mem n (all_func_names_set f) = true.
Proof.
  intros f k n H. apply all_func_names_set_spec, in_or_app. left.
  apply in_map_iff. exists (k,n). auto.
Qed.

Local Lemma block_names_in : forall f b n, In b (fn_blocks f) ->
  In n (flat_map (fun ph => match ph with Phi d _ ps => d :: value_temps (map snd ps) end)
                 (b_phis b) ++
        flat_map (fun i => map fst (inst_temp_defs i) ++ inst_uses i) (b_insts b) ++
        jump_uses (b_jump b)) -> nm_mem n (all_func_names_set f) = true.
Proof.
  intros f b n B H. apply all_func_names_set_spec, in_or_app. right.
  apply in_flat_map. exists b. auto.
Qed.

(** The name set includes the destination and incoming temporaries of each phi. *)
Lemma all_func_names_set_phi : forall f b d k ps n,
  In b (fn_blocks f) -> In (Phi d k ps) (b_phis b) ->
  (n = d \/ In n (value_temps (map snd ps))) ->
  nm_mem n (all_func_names_set f) = true.
Proof.
  intros f b d k ps n B P H. apply (block_names_in _ _ _ B), in_or_app.
  left. apply in_flat_map. exists (Phi d k ps). split; [exact P|].
  simpl. intuition congruence.
Qed.

(** The name set includes every temporary that an instruction defines or reads. *)
Lemma all_func_names_set_inst : forall f b i n,
  In b (fn_blocks f) -> In i (b_insts b) ->
  (In n (map fst (inst_temp_defs i)) \/ In n (inst_uses i)) ->
  nm_mem n (all_func_names_set f) = true.
Proof.
  intros f b i n B I H. apply (block_names_in _ _ _ B), in_or_app.
  right. apply in_or_app. left. apply in_flat_map. exists i.
  split; [exact I|now apply in_or_app].
Qed.

(** The name set includes each temporary that a terminating jump reads. *)
Lemma all_func_names_set_jump : forall f b n,
  In b (fn_blocks f) -> In n (jump_uses (b_jump b)) ->
  nm_mem n (all_func_names_set f) = true.
Proof.
  intros f b n B H. apply (block_names_in _ _ _ B), in_or_app.
  right. apply in_or_app. now right.
Qed.

(** The validator reads the first occurrence of the chosen base on the
    original chain. The pass searches the reversed chain for candidates
    and checks that both occurrences give the same bounds. *)
Lemma guard_base_spec : forall chain once defs body doms ih b olo ohi,
  guard_base chain once defs body doms ih = Some (b,olo,ohi) ->
  once_has once b = true /\
  (lookup b once = Some DParam \/ exists dl, nm_find b defs = Some dl /\
      Validate.mem dl body = false /\ dominates doms dl ih = true) /\
  first_some (fun e => if value_eqb (fst e) (Tmp b) then Some (snd e) else None)
             chain = Some (olo,ohi).
Proof.
  intros chain once defs body doms ih b olo ohi H.
  unfold guard_base in H. apply HalfCheckProof.first_some_spec in H
    as ([[n| |] [lo hi]] & Hin & E); try discriminate.
  cbv beta iota zeta in E.
  destruct (lookup n once) as [d|] eqn:D; [|discriminate].
  match type of E with context [if ?ok then _ else _] =>
    destruct ok eqn:O; [|discriminate] end.
  destruct (first_some _ chain) as [[lo' hi']|] eqn:S0; [|discriminate].
  destruct ((lo' =? lo) && (hi' =? hi)) eqn:T; [|discriminate].
  injection E as <- <- <-. apply andb_true_iff in T as [L U].
  apply Z.eqb_eq in L,U. subst lo' hi'. split; [unfold once_has; now rewrite D|].
  split; [|exact S0]. destruct d; [now left| |];
    right; destruct (nm_find n defs) as [dl|] eqn:Dl; try discriminate;
    apply andb_true_iff in O as [M Dom]; apply negb_true_iff in M; eauto.
Qed.

(** ## Loop membership and dominance *)

(** A loop header dominates its latches. Walking backward through their
    reachable predecessors preserves this property until the walk returns
    to the header. *)

Local Lemma sort_members {X} (cmp : X -> X -> Datatypes.comparison) xs x :
  In x (Order.sort cmp xs) -> In x xs.
Proof.
  unfold Order.sort. intro H. apply (Permutation_in _ (CheckRenewProof.msort_perm cmp xs)).
  revert H. generalize (msort cmp xs). induction l as [|a l IH]; [auto|].
  destruct l as [|b l]; [auto|]. cbn [dedup]. destruct (cmp a b);
    cbn [In]; intuition.
Qed.

Local Lemma group_members {K V} (eqk : K -> K -> bool)
    (sound : forall x y, eqk x y = true -> x = y) (ps : list (K*V)) k vs v :
  In (k,vs) (group_by_key eqk ps) -> In v vs -> In (k,v) ps.
Proof.
  assert (G : forall rest cur acc, In (k,vs) (group_by_key_go eqk cur acc rest) ->
    In v vs -> (k = cur /\ In v acc) \/ In (k,v) rest).
  { induction rest as [|[k1 v1] rest IH]; intros cur acc H V0;
      cbn [group_by_key_go In] in H.
    - destruct H as [E|[]]. injection E as <- <-. apply in_rev in V0. auto.
    - destruct (eqk cur k1) eqn:E.
      + apply sound in E. subst k1. destruct (IH _ _ H V0) as [[-> [<-|I]]|I];
          cbn [In]; auto.
      + destruct H as [E'|H].
        * injection E' as <- <-. apply in_rev in V0. auto.
        * destruct (IH _ _ H V0) as [[-> [<-|[]]]|I]; cbn [In]; auto. }
  destruct ps as [|[cur t] ps]; [contradiction|].
  intros H V0. destruct (G _ _ _ H V0) as [[-> [<-|[]]]|I]; cbn [In]; auto.
Qed.

Local Lemma fold_keeps {X A} (P0 : A -> Prop) (step0 : A -> X -> A) xs :
  (forall x a, In x xs -> P0 a -> P0 (step0 a x)) ->
  forall a, P0 a -> P0 (fold_left step0 xs a).
Proof.
  induction xs as [|x xs IH]; cbn [fold_left In]; intros S0 a I; [exact I|].
  apply IH; [intros; apply S0; auto|apply S0; auto].
Qed.

Local Lemma loop_body_closed fuel preds doms (h : name) :
  forall pending seen acc,
  nm_mem h seen = true ->
  (forall x, In x pending -> is_reachable doms x = true -> dominates doms h x = true) ->
  (forall x, In x acc -> dominates doms h x = true) ->
  (forall b ps p, dominates doms h b = true -> h <> b ->
     nm_find b preds = Some ps -> In p ps -> is_reachable doms p = true ->
     dominates doms h p = true) ->
  forall x, In x (loop_body fuel preds doms pending seen acc) -> dominates doms h x = true.
Proof.
  induction fuel as [|fuel IH]; intros pending seen acc Hseen Hpend Hacc Back;
    destruct pending as [|b pending]; cbn [loop_body]; try exact Hacc.
  destruct (nm_mem b seen || negb (nm_mem b doms)) eqn:Skip.
  - apply IH; auto. intros; apply Hpend; auto using in_cons.
  - apply orb_false_iff in Skip as [New Rb]. apply negb_false_iff in Rb.
    assert (D : dominates doms h b = true) by (apply Hpend; [now left|exact Rb]).
    apply IH; [rewrite nm_mem_add; destruct (name_eqb h b); auto| | |exact Back].
    + intros x H Rx. apply in_app_or in H as [H|H]; [|apply Hpend; auto using in_cons].
      destruct (nm_find b preds) as [ps|] eqn:E; [|contradiction].
      eapply Back; eauto. congruence.
    + intros x [<-|H]; auto.
Qed.

(** The header dominates every block that the backward walk adds to the loop. *)
Lemma natural_loops_dominates : forall bs g idom doms h body l,
  no_dups (map b_label bs) = true ->
  func_cfg bs = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  In (h,body) (natural_loops g doms) -> In l body -> dominates doms h l = true.
Proof.
  intros bs g idom doms h body l Nd G I D L B.
  destruct bs as [|entry bs]; [discriminate|].
  assert (BD : block_intervals (entry :: bs) = Some doms)
    by (unfold block_intervals; now rewrite G,I).
  destruct (func_cfg_ok _ _ G) as [C _].
  unfold natural_loops in L. apply in_map_iff in L as [[header latches] [E Groups]].
  injection E as <- <-. unfold natural_loop in B. apply sort_members in B.
  assert (Latch : forall p, In p latches -> dominates doms header p = true).
  { intros p Hp. pose proof (group_members _ (fun x y => proj1 (name_eqb_true x y))
      _ _ _ _ Groups Hp) as Edge. apply sort_members in Edge.
    apply in_flat_map in Edge as [q [_ H]]. apply in_flat_map in H as [z [_ H]].
    destruct (dominates_by_interval doms z q) eqn:Dq; [|contradiction].
    destruct H as [E|[]]. now injection E as <- <-. }
  assert (NE : latches <> []).
  { clear -Groups. unfold group_by_key in Groups.
    destruct (Order.sort _ _) as [|[k v] rest]; [contradiction|].
    revert k v Groups. assert (Aux : forall ps k (acc : list name), acc <> [] ->
       In (header,latches) (group_by_key_go name_eqb k acc ps) -> latches <> []).
    { induction ps as [|[k1 v1] ps IH]; intros k acc N H; cbn [group_by_key_go] in H.
      - destruct H as [E|[]]. injection E as _ <-. intro Nil; apply N; now rewrite <- (rev_involutive acc), Nil.
      - destruct (name_eqb k k1); [eapply IH; [|exact H]; discriminate|].
        destruct H as [E|H]; [injection E as _ <-; intro Nil; apply N; now rewrite <- (rev_involutive acc), Nil|].
        eapply IH; [|exact H]; discriminate. }
    intros k v Groups. eapply Aux; [|exact Groups]; discriminate. }
  eapply loop_body_closed; [rewrite nm_mem_add, term_eqb_refl; reflexivity| | | |exact B].
  - intros; now apply Latch.
  - intros x [<-|[]]. destruct latches as [|p ps]; [contradiction|].
    apply (dominates_refl _ _ _ BD).
    exact (proj1 (dominates_reachable _ _ _ BD _ _ (Latch p (or_introl eq_refl)))).
  - intros b ps p Db N P Hp R. destruct (dom_edge _ _ _ BD p b header Nd R
      (cfg_ok_pred_edge _ _ C _ _ _ P Hp) Db); congruence.
Qed.

Record placement_tree bs g idom doms : Prop := {
  tree_label : forall l, is_reachable doms l = true -> In l (map b_label bs);
  tree_root : forall l, is_reachable doms l = true -> dominates doms (cfg_entry g) l = true;
  tree_parent : forall l p, is_reachable doms l = true -> nm_find l idom = Some p ->
    dominates doms p l = true /\ rank g p < rank g l;
  tree_next : forall l, is_reachable doms l = true -> l <> cfg_entry g ->
    exists p, nm_find l idom = Some p;
  tree_rank : forall l, is_reachable doms l = true ->
    0 <= rank g l < Z.of_nat (length (cfg_rpo g));
  tree_compare : forall a b l, dominates doms a l = true -> dominates doms b l = true ->
    dominates doms a b = true \/ dominates doms b a = true
}.

Local Lemma placement_tree_spec bs g idom doms :
  func_cfg bs = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  placement_tree bs g idom doms.
Proof.
  intros G I D. destruct (func_cfg_ok _ _ G) as [C _].
  destruct (cfg_ok_rpo _ _ C) as [rest [Rpo _]].
  destruct (cfg_idoms_ok _ _ _ G I) as [M [Ok Id]].
  unfold dom_intervals in D. destruct (dom_children g idom) as [kids|] eqn:K; [|discriminate].
  destruct (subtree_intervals _ _ _ _ _) as [[n ivs]|] eqn:Tree; [|discriminate].
  injection D as <-.
  destruct (dom_children_spec _ _ _ (func_cfg_nodup _ _ G) K) as [Children Child].
  assert (U : forall x y ks ts k, nm_find x kids = Some ks -> In k ks ->
      nm_find y kids = Some ts -> In k ts -> x = y).
  { intros x y ks ts k X H Y J. apply (Children _ _ X k) in H.
    apply (Children _ _ Y k) in J. intuition congruence. }
  destruct (si_ok_all _ U _ _ _ _ _ _ Tree) as (_ & _ & Found & _ & Dom & Inside).
  assert (Reach : forall l, is_reachable ivs l = true <-> desc kids (cfg_entry g) l).
  { intro l. unfold is_reachable. rewrite nm_mem_find. split.
    - intros [v V]. eapply Inside; [exact V|apply nm_find_empty].
    - intros H. destruct (Found _ H) as (a & b & F & _). eauto. }
  assert (Below : forall a b, dominates ivs a b = true <->
     desc kids (cfg_entry g) a /\ desc kids (cfg_entry g) b /\ desc kids a b).
  { intros a b. split.
    - unfold dominates, dominates_by_interval.
      destruct (nm_find a ivs) as [[pa la]|] eqn:A0; [|discriminate].
      destruct (nm_find b ivs) as [[pb lb]|] eqn:B0; [|discriminate].
      intros H. apply andb_true_iff in H as [L H]. apply Z.leb_le in L,H.
      pose proof (Inside _ _ A0 (nm_find_empty _ _)) as Ra.
      pose proof (Inside _ _ B0 (nm_find_empty _ _)) as Rb.
      repeat split; auto. now apply (proj1 (Dom _ _ _ _ _ _ Ra Rb A0 B0)).
    - intros [Ra [Rb Ab]]. destruct (Found _ Ra) as (pa & la & A0 & _).
      destruct (Found _ Rb) as (pb & lb & B0 & _).
      apply (proj2 (Dom _ _ _ _ _ _ Ra Rb A0 B0)) in Ab.
      unfold dominates, dominates_by_interval. rewrite A0,B0.
      apply andb_true_iff. split; apply Z.leb_le; lia. }
  assert (Listed : forall l, is_reachable ivs l = true -> In l (cfg_rpo g)).
  { intros l H. apply Reach in H as [k H]. destruct H.
    - rewrite Rpo. now left.
    - exact (proj1 (proj1 (Children _ _ H0 _) H1)). }
  constructor.
  - intros l Rl. destruct (cfg_ok_closed _ _ C _ (Listed l Rl)) as [ss [F _]].
    rewrite (cfg_ok_succs _ _ C) in F. apply block_succs_some in F as [b [B [<- _]]].
    now apply in_map.
  - intros l Rl. apply Reach in Rl. apply Below. auto using desc_refl.
  - intros l p Rl P0. pose proof (Listed _ Rl) as L. apply Reach in Rl as [k H].
    rewrite Id,nm_find_remove in P0.
    destruct (name_eqb l (cfg_entry g)) eqn:Ne; [discriminate|].
    destruct (idom_rank _ _ Ok (ex_intro _ _ Rpo) _ _ L P0) as [_ [[Eq _]|Lt]].
    { subst l. rewrite term_eqb_refl in Ne. discriminate. }
    split; [|exact Lt]. apply Below. destruct H as [|a ks l k A Ks J].
    { now rewrite term_eqb_refl in Ne. }
    apply (Children _ _ Ks _) in J as [_ Fj]. rewrite Id,nm_find_remove,Ne,P0 in Fj.
    injection Fj as <-. assert (E : desc kids p l).
    { eapply desc_kid; [apply desc_refl|exact Ks|].
      apply (Children _ _ Ks). split; [exact L|now rewrite Id,nm_find_remove,Ne]. }
    split; [now exists k|]. split; [apply (desc_trans kids _ p _); [now exists k|exact E]|exact E].
  - intros l H Ne. destruct (idoms_meet _ _ Ok _ (Listed _ H) Ne) as [p [P0 _]].
    exists p. rewrite Id,nm_find_remove,(proj2 (name_eqb_false _ _) Ne). exact P0.
  - intros l H. destruct (in_split _ _ (Listed _ H)) as [a [b E]].
    rewrite (proj2 (rank_at _ _ Ok _ _ _ E)), E, length_app.
    cbn [length]. lia.
  - intros a b l A B. apply Below in A as [Ra [Rl [i Ai]]].
    apply Below in B as [Rb [_ [j Bj]]].
    destruct (descn_back _ U _ _ _ Ai _ _ Bj); [left|right]; apply Below; auto.
Qed.

Local Lemma indexed_loops : forall loops idom l ls lp,
  nm_find l (build_block_loops loops idom) = Some ls -> In lp ls ->
  In (li_header lp, li_body lp) loops /\ In l (li_body lp) /\
  nm_find (li_header lp) idom = Some (li_idom lp).
Proof.
  intros loops idom. unfold build_block_loops.
  set (infos := flat_map _ loops).
  assert (Info : forall lp, In lp infos ->
     In (li_header lp, li_body lp) loops /\ nm_find (li_header lp) idom = Some (li_idom lp)).
  { intros lp H. unfold infos in H. apply in_flat_map in H as [[h body] [L H]].
    cbn [fst snd] in H. destruct (nm_find h idom) as [p|] eqn:P0; [|contradiction].
    destruct H as [<-|[]]. auto. }
  set (sorted := msort _ infos).
  assert (Sorted : forall lp, In lp sorted -> In lp infos).
  { intros lp H. exact (Permutation_in lp (CheckRenewProof.msort_perm _ _) H). }
  revert Sorted. induction sorted as [|cur rest IH]; intros All l ls lp F J.
  - rewrite nm_find_empty in F. discriminate.
  - cbn [fold_right] in F.
    set (good := fun m : nmap (list loop_info) => forall l ls lp,
       nm_find l m = Some ls -> In lp ls ->
       In (li_header lp,li_body lp) loops /\ In l (li_body lp) /\
       nm_find (li_header lp) idom = Some (li_idom lp)).
    revert F J. apply (fun H : good _ => H l ls lp).
    apply fold_keeps.
    + intros label m Member Good l' ls' lp' F J. rewrite nm_find_add in F.
      destruct (name_eqb l' label) eqn:Eq; [|exact (Good _ _ _ F J)].
      apply name_eqb_true in Eq. subst l'. injection F as <-.
      destruct J as [<-|J].
      * destruct (Info _ (All _ (or_introl eq_refl))). auto.
      * destruct (nm_find label m) as [old|] eqn:Old; [exact (Good _ _ _ Old J)|contradiction].
    + intros l' ls' lp'. apply IH. intros; apply All; now right.
Qed.

(** A block’s loop entry identifies its header and the header’s immediate dominator. The latter labels a reachable block and strictly dominates the header. *)
Lemma build_block_loops_dominance : forall bs g idom doms l ls lp,
  no_dups (map b_label bs) = true ->
  func_cfg bs = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  nm_find l (build_block_loops (natural_loops g doms) idom) = Some ls -> In lp ls ->
  nm_find (li_header lp) idom = Some (li_idom lp) /\
  dominates doms (li_idom lp) (li_header lp) = true /\ li_idom lp <> li_header lp /\
  dominates doms (li_header lp) l = true /\ is_reachable doms (li_idom lp) = true /\
  In (li_idom lp) (map b_label bs).
Proof.
  intros bs g idom doms l ls lp Nd G I D F J.
  destruct (indexed_loops _ _ _ _ _ F J) as [L [B P0]].
  pose proof (natural_loops_dominates _ _ _ _ _ _ _ Nd G I D L B) as H.
  pose proof (placement_tree_spec _ _ _ _ G I D) as T.
  destruct bs as [|e bs]; [discriminate|].
  assert (BD : block_intervals (e :: bs) = Some doms) by (unfold block_intervals; now rewrite G,I).
  destruct (dominates_reachable _ _ _ BD _ _ H) as [R _].
  destruct (tree_parent _ _ _ _ T _ _ R P0) as [Dh Lt].
  destruct (dominates_reachable _ _ _ BD _ _ Dh) as [Rp _].
  repeat split; auto; [intro E; rewrite E in Lt; lia|eapply tree_label; eauto].
Qed.

(** ## Guard placement *)

(** Requests for the same base can come from several loop headers. The
    pass walks up their dominator chains until a single block dominates
    every header in the group. *)

(** When the search returns a block, that block dominates both starting blocks. *)
Lemma nearest_common_dom_sound : forall bs g idom doms a b,
  func_cfg bs = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  is_reachable doms a = true -> is_reachable doms b = true ->
  let x := nearest_common_dom (S (length (cfg_rpo g))) idom doms a b in
  dominates doms x a = true /\ dominates doms x b = true.
Proof.
  intros bs g idom doms a b G I D Ra Rb.
  pose proof (placement_tree_spec _ _ _ _ G I D) as T.
  destruct bs as [|entry bs]; [discriminate|].
  assert (BD : block_intervals (entry :: bs) = Some doms)
    by (unfold block_intervals; now rewrite G,I).
  assert (Walk : forall fuel b, is_reachable doms b = true ->
    rank g b < Z.of_nat fuel ->
    let x := nearest_common_dom fuel idom doms a b in
    dominates doms x a = true /\ dominates doms x b = true).
  { induction fuel as [|fuel IH]; intros y Ry Lt.
    - pose proof (tree_rank _ _ _ _ T y Ry). lia.
    - cbn [nearest_common_dom]. destruct (dominates_by_interval doms y a) eqn:Da.
      + split; [exact Da|exact (dominates_refl _ _ _ BD _ Ry)].
      + assert (Ne : y <> cfg_entry g).
        { intro E. subst y. exact (diff_false_true (eq_trans (eq_sym Da) (tree_root _ _ _ _ T _ Ra))). }
        destruct (tree_next _ _ _ _ T _ Ry Ne) as [p P0]. rewrite P0.
        destruct (tree_parent _ _ _ _ T _ _ Ry P0) as [Py Rank].
        destruct (dominates_reachable _ _ _ BD _ _ Py) as [Rp _].
        destruct (IH p Rp ltac:(lia)) as [A0 B0]. split; [exact A0|].
        eapply dominates_trans; eauto. }
  apply Walk; [exact Rb|]. pose proof (tree_rank _ _ _ _ T b Rb). lia.
Qed.

Local Lemma common_fold_sound bs g idom doms
    (G : func_cfg bs = Some g) (I : cfg_idoms g = Some idom)
    (D : dom_intervals g idom = Some doms) ihs ih0 :
  (forall y, In y (ih0 :: ihs) -> is_reachable doms y = true) ->
  let x := fold_left (fun acc ih => nearest_common_dom (S (length (cfg_rpo g))) idom doms ih acc)
                     ihs ih0 in
  forall y, In y (ih0 :: ihs) -> dominates doms x y = true.
Proof.
  destruct bs as [|e bs]; [discriminate|].
  assert (BD : block_intervals (e :: bs) = Some doms) by (unfold block_intervals; now rewrite G,I).
  revert ih0. induction ihs as [|ih ihs IH]; intros ih0 R x y H.
  - destruct H as [<-|[]]. apply (dominates_refl _ _ _ BD), R; now left.
  - subst x. cbn [fold_left]. set (p := nearest_common_dom (S (length (cfg_rpo g))) idom doms ih ih0).
    destruct (nearest_common_dom_sound _ _ _ _ ih ih0 G I D (R ih (or_intror (or_introl eq_refl)))
      (R ih0 (or_introl eq_refl))) as [A B]. fold p in A,B.
    specialize (IH p). assert (R0 : forall z, In z (p :: ihs) -> is_reachable doms z = true).
    { intros z [<-|J]; [exact (proj1 (dominates_reachable _ _ _ BD _ _ A))|].
      apply R. right. now right. }
    specialize (IH R0). destruct H as [<-|[<-|J]];
      [eapply (dominates_trans _ _ _ BD); [apply IH; now left|exact B]
      |eapply (dominates_trans _ _ _ BD); [apply IH; now left|exact A]
      |apply IH; now right].
Qed.

Local Lemma place_group_origin reqs loop_of cmp b tag lk ihs ih :
  In ((b,tag,lk),ihs)
    (group_by_key
      (fun a b => let '(b1,t1,l1) := a in let '(b2,t2,l2) := b in
        name_eqb b1 b2 && term_eqb t1 t2 && opt_loop_eqb l1 l2)
      (map (fun p => let '(b,t,lk,ih) := p in ((b,t,lk),ih))
        (Order.sort cmp (map (fun r => (pr_base r,pr_tag r,loop_of_block loop_of (pr_ih r),pr_ih r)) reqs)))) ->
  In ih ihs -> exists r, In r reqs /\ pr_base r = b /\ pr_tag r = tag /\ pr_ih r = ih.
Proof.
  intros Gr J. match type of Gr with context [group_by_key ?test _] =>
    assert (Eq : forall a b, test a b = true -> a = b) end.
  { intros [[x k] l] [[y t] j] H. apply andb_true_iff in H as [H L].
    apply andb_true_iff in H as [X K]. apply term_eqb_eq in X,K. subst.
    destruct l,j; cbn [opt_loop_eqb] in L; try discriminate; auto.
    apply term_eqb_eq in L. now subst. }
  pose proof (group_members _ Eq _ _ _ _ Gr J) as Pair.
  apply in_map_iff in Pair as [[[[b' t'] l'] ih'] [E J0]].
  injection E as <- <- <- <-. apply sort_members,in_map_iff in J0 as [r [E Jr]].
  injection E as E1 E2 _ E3. eauto 8.
Qed.

(** Each successful lookup identifies an original request and a reachable placement that dominates its requested block. If the base has a defining block, that definition also dominates the placement. *)
Lemma guard_places_sound : forall bs g idom doms defs loop_of reqs b tag ih x,
  func_cfg bs = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  (forall r, In r reqs -> is_reachable doms (pr_ih r) = true /\
    In (pr_ih r) (map b_label bs) /\
    (forall dl, nm_find (pr_base r) defs = Some dl -> dominates doms dl (pr_ih r) = true)) ->
  nm_find (place_key b tag ih)
    (guard_places (cfg_entry g) (S (length (cfg_rpo g))) defs loop_of idom doms reqs) = Some x ->
  (exists r, In r reqs /\ pr_base r = b /\ pr_tag r = tag /\ pr_ih r = ih) /\
  is_reachable doms x = true /\ In x (map b_label bs) /\ dominates doms x ih = true /\
  (forall dl, nm_find b defs = Some dl -> dominates doms dl x = true).
Proof.
  intros bs g idom doms defs loop_of reqs b tag ih x G I D Req.
  pose proof (placement_tree_spec _ _ _ _ G I D) as T.
  destruct bs as [|e bs]; [discriminate|].
  assert (BD : block_intervals (e :: bs) = Some doms) by (unfold block_intervals; now rewrite G,I).
  set (good := fun (m : nmap name) => forall b tag ih x,
    nm_find (place_key b tag ih) m = Some x ->
    (exists r, In r reqs /\ pr_base r = b /\ pr_tag r = tag /\ pr_ih r = ih) /\
    is_reachable doms x = true /\ In x (map b_label (e :: bs)) /\ dominates doms x ih = true /\
    (forall dl, nm_find b defs = Some dl -> dominates doms dl x = true)).
  apply (fun H : good _ => H b tag ih x). unfold guard_places.
  apply fold_keeps; [|intros b' tag' ih' x' E; rewrite nm_find_empty in E; discriminate].
  intros [[[base k] lk] ihs] m Gr M. destruct ihs as [|ih0 ihs]; [exact M|].
  pose proof (fun y => place_group_origin _ _ _ _ _ _ _ y Gr) as Origin.
  assert (R : forall y, In y (ih0 :: ihs) -> is_reachable doms y = true).
  { intros y J. destruct (Origin _ J) as [r [Jr [_ [_ <-]]]]. exact (proj1 (Req r Jr)). }
  pose proof (common_fold_sound _ _ _ _ G I D _ _ R) as Common.
  set (x0 := fold_left _ ihs ih0) in Common |- *.
  assert (Avail : forall dl, nm_find base defs = Some dl ->
    forall y, In y (ih0 :: ihs) -> dominates doms dl y = true).
  { intros dl Dl y J. destruct (Origin _ J) as [r [Jr [B [_ Y]]]].
    destruct (Req _ Jr) as [_ [_ H]]. rewrite <- Y. apply H. now rewrite B. }
  set (dl := match nm_find base defs with Some d => d | None => cfg_entry g end).
  assert (Dall : forall y, In y (ih0 :: ihs) -> dominates doms dl y = true).
  { unfold dl. destruct (nm_find base defs) eqn:E; [now apply Avail|].
    intros y J. apply (tree_root _ _ _ _ T),R,J. }
  set (x1 := if negb (name_eqb dl x0) && dominates_by_interval doms x0 dl then dl else x0).
  assert (X1 : (forall y, In y (ih0 :: ihs) -> dominates doms x1 y = true) /\
               dominates doms dl x1 = true).
  { unfold x1. destruct (name_eqb dl x0) eqn:Eq.
    - apply name_eqb_true in Eq. rewrite Eq. split; [exact Common|].
      apply (dominates_refl _ _ _ BD). exact (proj1 (dominates_reachable _ _ _ BD _ _
        (Common ih0 (or_introl eq_refl)))).
    - cbn [negb andb]. destruct (dominates_by_interval doms x0 dl) eqn:F.
      + split; [exact Dall|]. exact (dominates_refl _ _ _ BD _
          (proj1 (dominates_reachable _ _ _ BD _ _ (Dall ih0 (or_introl eq_refl))))).
      + split; [exact Common|]. destruct (tree_compare _ _ _ _ T _ _ _
          (Dall ih0 (or_introl eq_refl)) (Common ih0 (or_introl eq_refl))) as [H|H]; [exact H|unfold dominates in H; congruence]. }
  fold dl x1. apply fold_keeps; [|exact M].
  intros y acc J Good b' tag' ih' x' F. rewrite nm_find_add in F.
  destruct (name_eqb (place_key b' tag' ih') (place_key base k y)) eqn:Key; [|now apply Good].
  apply term_eqb_eq in Key. injection Key as -> -> ->.
  injection F as <-. split; [now apply Origin|].
  destruct (opt_loop_eqb (loop_of_block loop_of x1) lk).
  - pose proof (proj1 X1 y J) as Dy. pose proof (proj1 (dominates_reachable _ _ _ BD _ _ Dy)) as Rx.
    split; [exact Rx|]. split; [exact (tree_label _ _ _ _ T _ Rx)|].
    split; [exact Dy|]. intros d Find. replace d with dl; [exact (proj2 X1)|unfold dl; now rewrite Find].
  - pose proof (R y J) as Ry. split; [exact Ry|]. split; [exact (tree_label _ _ _ _ T _ Ry)|].
    split; [exact (dominates_refl _ _ _ BD _ Ry)|]. intros d Find. exact (Avail d Find y J).
Qed.

(** ## Guard allocation and instruction sites *)

(** Each candidate records the index of a full check and the span that its
    pointer needs. A guard can serve several sites when its bounds cover
    every span assigned to it. *)

Local Definition guard_inst gd :=
  Let (gd_name gd) W (SpanTest (gd_lo gd) (gd_hi gd)) [Tmp (gd_base gd)].

Local Definition guard_tuple gd :=
  (gd_place gd, gd_base gd, gd_kind gd, gd_lo gd, gd_hi gd).

Local Lemma allocated_guards names fuel k groups guards :
  alloc_guards names fuel k groups = Some guards ->
  NoDup (map gd_name guards) /\
  forall gd, In gd guards ->
    (nm_mem (gd_name gd) names = false /\ allowed_temp (gd_name gd) = true) /\ In (guard_tuple gd) groups.
Proof.
  revert names fuel k guards. induction groups as [|[[[[x b] gk] lo] hi] groups IH];
    intros names fuel k guards H; cbn [alloc_guards] in H.
  - injection H as <-. split; [constructor|contradiction].
  - destruct (fresh_prefixed_name _ _ _ _) as [[gn next]|] eqn:F; [|discriminate].
    destruct (alloc_guards _ _ _ _) as [gs|] eqn:Rest; [|discriminate].
    injection H as <-. destruct (IH _ _ _ _ Rest) as [N Every].
    split.
    + constructor; [|exact N]. intros J. apply in_map_iff in J as [gd [Eq J]].
      destruct (Every _ J) as [[Fresh _] _]. rewrite nm_mem_add,Eq,term_eqb_refl in Fresh. discriminate.
    + intros gd [<-|J]; cbn [gd_name guard_tuple gd_place gd_base gd_kind gd_lo gd_hi].
      * split; [|now left]. split.
        -- eapply fresh_prefixed_name_fresh. exact F.
        -- eapply fresh_prefixed_name_allowed. exact F.
      * destruct (Every _ J) as [[Fresh Name] Inp]. rewrite nm_mem_add in Fresh.
        destruct (name_eqb (gd_name gd) gn); [discriminate|]. auto using in_cons.
Qed.

Local Lemma merged_spans_fit spans lo hi :
  span_fits lo hi = true ->
  (forall l h, In (l,h) spans -> span_fits l h = true) ->
  forall l h, In (l,h) (merged_spans spans lo hi) -> span_fits l h = true.
Proof.
  revert lo hi. induction spans as [|[lo1 hi1] spans IH]; intros lo hi Fit All l h H.
  - destruct H as [E|[]]. injection E as <- <-. exact Fit.
  - cbn [merged_spans] in H. destruct (lo1 <=? hi + 64).
    + eapply IH; [|intros; apply All; now right|exact H].
      specialize (All _ _ (or_introl eq_refl)). unfold span_fits in *.
      rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt in *. lia.
    + destruct H as [E|H]; [injection E as <- <-; exact Fit|].
      eapply IH; [apply All; now left|intros; apply All; now right|exact H].
Qed.

Local Lemma cluster_fit k spans :
  (forall l h, In (l,h) spans -> span_fits l h = true) ->
  forall l h, In (l,h) (span_clusters k spans) -> span_fits l h = true.
Proof.
  intros Fit l h H. destruct k; cbn [span_clusters] in H.
  - match type of H with context [msort ?cmp spans] =>
      pose proof (CheckRenewProof.msort_perm cmp spans) as Pm;
      destruct (msort cmp spans) as [|[a b] rest] end; [contradiction|].
    eapply merged_spans_fit; [| |exact H]; intros; apply Fit;
      eapply Permutation_in; first [exact Pm|auto using in_eq,in_cons].
  - apply Fit. eapply sort_members; exact H.
Qed.

Local Definition site_candidate once defs doms outward l j ins c :=
  exists pre q hi r al p post lp olo ohi,
    ins = pre ++ Let q A (Check 0 hi r al) [p] :: post /\
    gc_label c = l /\ gc_idx c = j + Z.of_nat (length pre) /\
    In lp outward /\ gc_ih c = li_idom lp /\
    guard_base (guard_chain once p) once defs (li_body lp) doms (li_idom lp) =
      Some (gc_base c,olo,ohi) /\
    gc_lo c = olo /\ gc_hi c = ohi + hi /\ span_fits (gc_lo c) (gc_hi c) = true.

Local Lemma candidate_shift once defs doms outward l j pre ins c :
  site_candidate once defs doms outward l (j + Z.of_nat (length pre)) ins c ->
  site_candidate once defs doms outward l j (pre ++ ins) c.
Proof.
  intros (u & q & hi & r & al & p & post & lp & lo & hi' & -> & L & J & K).
  exists (pre ++ u),q,hi,r,al,p,post,lp,lo,hi'. rewrite app_assoc,length_app.
  repeat split; try tauto; lia.
Qed.


Local Lemma candidates_spec once defs doms outward l :
  forall ins j c, In c (guard_candidates_insts once defs doms outward l j ins) ->
  site_candidate once defs doms outward l j ins c.
Proof.
  fix IH 1. intros [|i ins] j c J; [contradiction|].
  cbn [guard_candidates_insts] in J.
  assert (Skip : In c (guard_candidates_insts once defs doms outward l (j+1) ins) ->
     site_candidate once defs doms outward l j (i::ins) c).
  { intro K. apply (candidate_shift _ _ _ _ _ _ [i]). now apply IH. }
  destruct i as [q cls op args| | | | | | | | | |]; try (apply Skip; exact J).
  destruct cls; try (apply Skip; exact J). destruct op; try (apply Skip; exact J).
  destruct lo; try (apply Skip; exact J). destruct args as [|p [|a args]]; try (apply Skip; exact J).
  destruct ins as [|acc tail]; [contradiction|].
  destruct (CheckRenew.renewable_access acc q); [|now apply Skip].
  destruct (first_some _ outward) as [[[[ih base] olo] ohi]|] eqn:Found; [|now apply Skip].
  apply in_app_or in J as [Here|J].
  - destruct (guard_worth _ _ _) eqn:Worth; [|contradiction]. destruct Here as [<-|[]].
    apply HalfCheckProof.first_some_spec in Found as [lp [Lp L]].
    destruct (guard_base _ _ _ _ _ _) as [[[b lo] hi']|] eqn:B; [|discriminate].
    injection L as <- <- <- <-.
    exists [],q,hi,r,align,p,(acc::tail),lp,lo,hi'.
    cbn [gc_base gc_idx gc_label gc_lo gc_hi gc_ih app length]. rewrite Z.add_0_r.
    repeat split; auto. destruct (lo =? hi'); [exact Worth|now apply andb_true_iff in Worth as [F _]].
  - apply (candidate_shift _ _ _ _ _ _ [Let q A (Check 0 hi r align) [p];acc]). now apply IH.
Qed.

Local Lemma def_block_origin bs n l :
  nm_find n (build_def_blocks bs) = Some l ->
  exists b, In b bs /\ b_label b = l /\
    ((exists ph, In ph (b_phis b) /\ match ph with Phi d _ _ => d = n end) \/
     (exists i k, In i (b_insts b) /\ In (n,k) (inst_temp_defs i))).
Proof.
  unfold build_def_blocks. intros H.
  match type of H with context [msort ?cmp ?xs] =>
    pose proof (CheckRenewProof.msort_perm cmp xs) as Pm;
    set (pairs := msort cmp xs) in H,Pm end.
  assert (J : In (n,l) pairs).
  { clear -H. induction pairs as [|[d label] rest IH]; cbn [fold_right fst snd] in H.
    - rewrite nm_find_empty in H. discriminate.
    - rewrite nm_find_add in H. destruct (name_eqb n d) eqn:E.
      + apply term_eqb_eq in E. injection H as <-. subst n; now left.
      + right; now apply IH. }
  apply (Permutation_in _ Pm),in_flat_map in J as [b [B J]].
  apply in_app_or in J as [J|J].
  - apply in_map_iff in J as [[d k ps] [E P]]. injection E as -> <-.
    exists b. split; [exact B|]. split; [reflexivity|]. left; exists (Phi n k ps); auto.
  - apply in_flat_map in J as [i [J K]]. apply in_map_iff in K as [[d k] [E K]].
    injection E as -> <-. exists b. split; [exact B|]. split; [reflexivity|]. right; eauto.
Qed.

Local Lemma once_param_no_block f n :
  lookup n (single_definitions f) = Some DParam -> nm_find n (build_def_blocks (fn_blocks f)) = None.
Proof.
  intros D. destruct (nm_find _ _) as [l|] eqn:L; [|reflexivity].
  apply def_block_origin in L as [b [B [_ Site]]].
  assert (Unique : forall d, In (n,d) (all_defs f) -> d = DParam).
  { intros d H. eapply HalfCheckProof.once_unique_def; [unfold once_has; now rewrite D|exact H|].
    apply lookup_some_in in D as [k [E J]]. apply term_eqb_eq in E. subst k.
    now apply filter_In in J as [J _]. }
  assert (Body : forall d, In (n,d)
     (map (fun ph => match ph with Phi d _ _ => (d,DPhi ph) end) (b_phis b) ++
      flat_map (fun i => map (fun dk => (fst dk,DInst i)) (inst_temp_defs i)) (b_insts b)) ->
     d = DParam).
  { intros d J. apply Unique,in_or_app. right. apply in_flat_map. eauto. }
  destruct Site as [[[dst k ps] [P Eq]]|[i [k [J K]]]].
  - subst dst. assert (DPhi (Phi n k ps) = DParam); [apply Body,in_or_app; left;
      apply in_map_iff; exists (Phi n k ps); auto|discriminate].
  - assert (DInst i = DParam); [|discriminate]. apply Body,in_or_app; right.
    apply in_flat_map. exists i. split; [exact J|]. apply in_map_iff. exists (n,k); auto.
Qed.

Local Definition cand_req c := mkPlaceReq (gc_base c) (guard_kind_term (gc_kind c)) (gc_ih c).
Local Definition cand_place (places : nmap name) c :=
  nm_find (place_key (gc_base c) (guard_kind_term (gc_kind c)) (gc_ih c)) places.

Local Definition guard_blocks_for guards l := filter (fun gd => name_eqb (gd_place gd) l) guards.

Local Definition rewritten_block sites guards b :=
  mkBlock (b_label b) (b_phis b)
    (guarded_insts sites (b_label b) 0 (b_insts b) ++
     map guard_inst (guard_blocks_for guards (b_label b))) (b_jump b).

Local Lemma rewrite_append sites l j ins extras :
  guarded_insts sites l j (ins ++ map guard_inst extras) =
  guarded_insts sites l j ins ++ map guard_inst extras.
Proof.
  revert j. induction ins as [|i ins IH]; intros j; cbn [guarded_insts app].
  - revert j. induction extras as [|gd extras IH]; intros j; [reflexivity|].
    cbn [map guarded_insts]. destruct (nm_find _ sites); cbn [guard_inst]; f_equal; apply IH.
  - now rewrite IH.
Qed.

Local Definition append_each guards b := mkBlock (b_label b) (b_phis b)
  (b_insts b ++ map guard_inst (guard_blocks_for guards (b_label b))) (b_jump b).

Local Lemma map_id_ext {X} (g : X -> X) xs :
  (forall x, In x xs -> g x = x) -> map g xs = xs.
Proof.
  intros H. induction xs as [|x xs IH]; [reflexivity|]. cbn [map].
  rewrite H by now left. f_equal. apply IH. intros; apply H; now right.
Qed.

Local Lemma append_one gd bs : NoDup (map b_label bs) ->
  append_guard_blocks gd bs = map (append_each [gd]) bs.
Proof.
  intro N. induction bs as [|b bs IH]; [reflexivity|]. inversion N as [|? ? NotIn Tail].
  cbn [append_guard_blocks map]. destruct (name_eqb (b_label b) (gd_place gd)) eqn:E.
  - apply term_eqb_eq in E. unfold append_each at 1; unfold guard_blocks_for; cbn [filter]. rewrite <- E,term_eqb_refl.
    f_equal. symmetry. apply map_id_ext. intros c J. unfold append_each,guard_blocks_for.
    cbn [filter]. destruct (name_eqb (gd_place gd) (b_label c)) eqn:C.
    + apply term_eqb_eq in C. exfalso. apply NotIn. rewrite E,C. now apply in_map.
    + cbn [map]. rewrite app_nil_r. now destruct c.
  - apply name_eqb_false in E. unfold append_each at 1; unfold guard_blocks_for; cbn [filter].
    rewrite (proj2 (name_eqb_false _ _) (not_eq_sym E)). cbn [map].
    rewrite app_nil_r,IH by exact Tail. now destruct b.
Qed.

Local Lemma append_all guards bs : NoDup (map b_label bs) ->
  fold_left (fun bs gd => append_guard_blocks gd bs) guards bs = map (append_each guards) bs.
Proof.
  revert bs. induction guards as [|gd guards IH]; intros bs N; cbn [fold_left].
  - symmetry. apply map_id_ext. intros [l ph ins j] _. unfold append_each,guard_blocks_for.
    cbn. now rewrite app_nil_r.
  - rewrite append_one by exact N. rewrite IH by (rewrite map_map; exact N).
    rewrite map_map. apply map_ext. intros b. unfold append_each,guard_blocks_for.
    cbn [b_label b_phis b_insts b_jump filter]. destruct (name_eqb (gd_place gd) (b_label b));
      cbn [map]; now rewrite <- app_assoc.
Qed.

Local Lemma rewrite_blocks sites guards bs : NoDup (map b_label bs) ->
  map (fun b => mkBlock (b_label b) (b_phis b) (guarded_insts sites (b_label b) 0 (b_insts b)) (b_jump b))
      (fold_left (fun bs gd => append_guard_blocks gd bs) guards bs) =
  map (rewritten_block sites guards) bs.
Proof.
  intro N. rewrite append_all,map_map by exact N. apply map_ext.
  intro b. unfold append_each,rewritten_block. cbn [b_label b_phis b_insts b_jump].
  now rewrite rewrite_append.
Qed.

Local Definition source_candidate f doms c :=
  exists blk pre q hi r al p post lp olo ohi,
    In blk (fn_blocks f) /\ b_insts blk = pre ++ Let q A (Check 0 hi r al) [p] :: post /\
    gc_label c = b_label blk /\ gc_idx c = Z.of_nat (length pre) /\
    gc_ih c = li_idom lp /\ dominates doms (gc_ih c) (li_header lp) = true /\
    gc_ih c <> li_header lp /\ dominates doms (li_header lp) (gc_label c) = true /\
    is_reachable doms (gc_ih c) = true /\ In (gc_ih c) (map b_label (fn_blocks f)) /\
    guard_base (guard_chain (single_definitions f) p) (single_definitions f)
      (build_def_blocks (fn_blocks f)) (li_body lp) doms (li_idom lp) = Some (gc_base c,olo,ohi) /\
    gc_lo c = olo /\ gc_hi c = ohi + hi /\ span_fits (gc_lo c) (gc_hi c) = true.

Local Lemma source_candidates f g idom doms :
  no_dups (map b_label (fn_blocks f)) = true ->
  func_cfg (fn_blocks f) = Some g -> cfg_idoms g = Some idom -> dom_intervals g idom = Some doms ->
  let bl := build_block_loops (natural_loops g doms) idom in
  forall c, In c (flat_map (fun b =>
    match nm_find (b_label b) bl with
    | Some ls => guard_candidates_insts (single_definitions_fast f) (build_def_blocks (fn_blocks f))
                     doms ls (b_label b) 0 (b_insts b)
    | None => [] end) (fn_blocks f)) -> source_candidate f doms c.
Proof.
  intros Nd G I D bl c J. apply in_flat_map in J as [blk [B J]].
  destruct (nm_find _ bl) as [ls|] eqn:L; [|contradiction].
  apply candidates_spec in J as (pre & q & hi & r & al & p & post & lp & olo & ohi &
    Ins & Label & Idx & Lp & Header & Base & Lo & Hi & Fit).
  destruct (build_block_loops_dominance _ _ _ _ _ _ _ Nd G I D L Lp) as
    (_ & Dh & Ne & Dl & Rh & Lab).
  exists blk,pre,q,hi,r,al,p,post,lp,olo,ohi. rewrite single_definitions_fast_eq in Base.
  rewrite Label,Header in *. repeat split; auto.
Qed.

Local Definition placed_candidate f doms c x :=
  source_candidate f doms c /\ is_reachable doms x = true /\
  In x (map b_label (fn_blocks f)) /\ dominates doms x (gc_ih c) = true /\
  (forall dl, nm_find (gc_base c) (build_def_blocks (fn_blocks f)) = Some dl ->
     dominates doms dl x = true).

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
  - rewrite (once_param_no_block _ _ Param) in F. discriminate.
  - rewrite F in Def. injection Def as <-. now rewrite Header.
Qed.

Local Definition assigned c gd :=
  gd_base gd = gc_base c /\ gd_kind gd = gc_kind c /\
  gd_lo gd <= gc_lo c /\ gc_hi c <= gd_hi gd.

Local Definition plan_for f doms sites guards :=
  NoDup (map gd_name guards) /\
  (forall gd, In gd guards ->
    (nm_mem (gd_name gd) (all_func_names_set f) = false /\ allowed_temp (gd_name gd) = true) /\
    span_fits (gd_lo gd) (gd_hi gd) = true /\
    exists c, gd_base gd = gc_base c /\ placed_candidate f doms c (gd_place gd)) /\
  (forall l j gn, nm_find (CheckRenew.site_key l j) sites = Some gn ->
    exists c gd, gc_label c = l /\ gc_idx c = j /\ In gd guards /\ gd_name gd = gn /\
      assigned c gd /\ placed_candidate f doms c (gd_place gd)).

Local Definition site_step places guards (m : nmap name) c :=
  match cand_place places c with
  | Some x =>
    match first_some (fun gd =>
      if name_eqb (gd_place gd) x && name_eqb (gd_base gd) (gc_base c)
         && guard_kind_eqb (gd_kind gd) (gc_kind c)
         && (gd_lo gd <=? gc_lo c) && (gc_hi c <=? gd_hi gd)
      then Some (gd_name gd) else None) guards with
    | Some gn => nm_add (CheckRenew.site_key (gc_label c) (gc_idx c)) gn m
    | None => m end
  | None => m end.

Local Lemma sites_origin cs places guards l j gn :
  nm_find (CheckRenew.site_key l j) (fold_left (site_step places guards) cs nm_empty) = Some gn ->
  exists c gd, In c cs /\ gc_label c = l /\ gc_idx c = j /\ In gd guards /\ gd_name gd = gn /\
    assigned c gd /\ cand_place places c = Some (gd_place gd).
Proof.
  set (good := fun m => forall l j gn, nm_find (CheckRenew.site_key l j) m = Some gn ->
    exists c gd, In c cs /\ gc_label c = l /\ gc_idx c = j /\ In gd guards /\ gd_name gd = gn /\
    assigned c gd /\ cand_place places c = Some (gd_place gd)).
  apply (fun H : good _ => H l j gn). apply fold_keeps;
    [|intros i y n F; rewrite nm_find_empty in F; discriminate].
  intros c m J Good. unfold site_step. destruct (cand_place places c) as [x|] eqn:Place; [|exact Good].
  destruct (first_some _ guards) as [n|] eqn:Find; [|exact Good]. intros l' j' gn' F.
  rewrite nm_find_add in F. destruct (name_eqb _ _) eqn:Eq; [|now apply Good].
  apply term_eqb_eq in Eq. injection Eq as -> ->. injection F as <-.
  apply HalfCheckProof.first_some_spec in Find as [gd [Gd Find]].
  destruct (andb _ _) eqn:OK; [|discriminate]. injection Find as <-.
  repeat rewrite andb_true_iff in OK. destruct OK as [[[[Pl Ba] Kind] Lo] Hi].
  apply term_eqb_eq in Pl,Ba. apply Z.leb_le in Lo,Hi.
  assert (Kd : gd_kind gd = gc_kind c) by (destruct (gd_kind gd),(gc_kind c); first [reflexivity|discriminate]).
  exists c,gd. unfold assigned. rewrite Pl. auto 12.
Qed.

Local Lemma grouped_guards cs (places : nmap name) cmp out :
  let pairs := flat_map (fun c => match cand_place places c with
    | Some x => [((x,gc_base c,gc_kind c),(gc_lo c,gc_hi c))] | None => [] end) cs in
  let groups := group_by_key (fun a b => let '(x1,b1,k1) := a in let '(x2,b2,k2) := b in
    name_eqb x1 x2 && name_eqb b1 b2 && guard_kind_eqb k1 k2) (msort cmp pairs) in
  In out (flat_map (fun grp => let '((x,b,k),sps) := grp in
    map (fun lh => (x,b,k,fst lh,snd lh)) (span_clusters k sps)) groups) ->
  (forall c, In c cs -> span_fits (gc_lo c) (gc_hi c) = true) ->
  let '(x,b,k,lo,hi) := out in
  span_fits lo hi = true /\ exists c, In c cs /\ gc_base c = b /\ cand_place places c = Some x.
Proof.
  intros pairs groups H Fit. apply in_flat_map in H as [[[[x b] k] spans] [Gr H]].
  apply in_map_iff in H as [[lo hi] [<- Cl]]. cbn [fst snd].
  assert (Src : forall lo hi, In (lo,hi) spans -> exists c,
      In c cs /\ gc_base c = b /\ cand_place places c = Some x /\ gc_lo c = lo /\ gc_hi c = hi).
  { intros a z J. unfold groups in Gr. match type of Gr with context [group_by_key ?test _] =>
      assert (Eq : forall a b, test a b = true -> a = b) end.
    { intros [[x1 b1] k1] [[x2 b2] k2] OK.
      repeat rewrite andb_true_iff in OK. destruct OK as [[X B] K].
      apply term_eqb_eq in X,B. destruct k1,k2; try discriminate; congruence. }
    pose proof (group_members _ Eq _ _ _ _ Gr J) as Pair.
    apply (Permutation_in _ (CheckRenewProof.msort_perm _ _)),in_flat_map in Pair as [c [C H]].
    destruct (cand_place places c) as [dest|] eqn:P0; [|contradiction].
    destruct H as [E|[]]. injection E as -> B _ L U. exists c. auto. }
  split.
  - eapply cluster_fit; [|exact Cl]. intros a z J.
    destruct (Src _ _ J) as (c & C & _ & _ & <- & <-). now apply Fit.
  - destruct spans as [|[a z] spans]; [destruct k; contradiction|].
    destruct (Src _ _ (or_introl eq_refl)) as (c & C & B & P0 & _). eauto.
Qed.

Local Definition with_blocks f bs :=
  mkFunc (fn_name f) (fn_linkage f) (fn_ret f) (fn_params f) bs.

Local Lemma function_plan f :
  guard_checks_func f = f \/ exists doms sites guards,
    block_intervals (fn_blocks f) = Some doms /\ no_dups (map b_label (fn_blocks f)) = true /\
    setjmp_func f = false /\ plan_for f doms sites guards /\
    guard_checks_func f = with_blocks f (map (rewritten_block sites guards) (fn_blocks f)).
Proof.
  unfold guard_checks_func. destruct (setjmp_func f || negb _) eqn:Skip; [auto|].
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
  match goal with |- context [alloc_guards ?names ?fuel ?k ?groups] =>
    destruct (alloc_guards names fuel k groups) as [guards|] eqn:Alloc end; [|auto].
  right. exists doms,(fold_left (site_step places guards) cs nm_empty),guards.
  split; [unfold block_intervals; now rewrite G,I|]. split; [exact Nd|]. split; [exact Sj|].
  split; [|unfold with_blocks; f_equal; apply rewrite_blocks; now apply PizlonateProof.nodup_names].
  destruct (allocated_guards _ _ _ _ _ Alloc) as [N Every]. split; [exact N|]. split.
  - intros gd J. destruct (Every _ J) as [Fresh Member]. split; [exact Fresh|].
    destruct gd as [gn x b k lo hi]. unfold guard_tuple in Member; cbn [gd_place gd_base gd_kind gd_lo gd_hi] in Member |- *.
    eapply (grouped_guards cs places _ (x,b,k,lo,hi)) in Member.
    + destruct Member as [F [a [C [B P0]]]]. split; [exact F|]. exists a. split; [congruence|eauto].
    + intros a C. destruct (Src _ C) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & H). tauto.
  - intros l j gn F. apply sites_origin in F as (a & gd & C & Lab & Idx & J & Name & A0 & P0).
    exists a,gd. auto 8.
Qed.

(** ## Executable refinement *)

(** The refinement checker collects the new names in block order. Each
    guard belongs to one block, so this traversal collects a permutation
    of the names in allocation order. *)

Local Lemma flat_map_ext_in {A B} (g h : A -> list B) xs :
  (forall x, In x xs -> g x = h x) -> flat_map g xs = flat_map h xs.
Proof.
  induction xs as [|x xs IH]; intros E; cbn [flat_map]; [reflexivity|].
  rewrite E by now left. f_equal. apply IH. intros; apply E; now right.
Qed.

Local Lemma gather_guards guards bs :
  NoDup (map b_label bs) ->
  (forall gd, In gd guards -> In (gd_place gd) (map b_label bs)) ->
  Permutation (flat_map (fun b => guard_blocks_for guards (b_label b)) bs) guards.
Proof.
  intros N Loc. induction guards as [|gd gs IH].
  - induction bs as [|b bs IH]; [constructor|]. cbn [flat_map guard_blocks_for filter app].
    apply IH; [now inversion N|contradiction].
  - specialize (IH (fun d J => Loc d (or_intror J))).
    eapply Permutation_trans; [|apply perm_skip,IH].
    specialize (Loc gd (or_introl eq_refl)). clear IH.
    induction bs as [|b bs IH]; [contradiction|]. inversion N as [|? ? NotIn Tail].
    cbn [flat_map]. unfold guard_blocks_for at 1. cbn [filter].
    destruct (name_eqb (gd_place gd) (b_label b)) eqn:Eq.
    + apply term_eqb_eq in Eq. apply perm_skip. apply Permutation_app_head.
      assert (Same : flat_map (fun b => guard_blocks_for (gd::gs) (b_label b)) bs =
                     flat_map (fun b => guard_blocks_for gs (b_label b)) bs).
      { apply flat_map_ext_in. intros a J. unfold guard_blocks_for. cbn [filter].
        destruct (name_eqb (gd_place gd) (b_label a)) eqn:F; [|reflexivity].
        apply term_eqb_eq in F. exfalso. apply NotIn. rewrite <- Eq,F. now apply in_map. }
      rewrite Same. reflexivity.
    + eapply Permutation_trans; [apply Permutation_app_head,IH; [exact Tail|]|symmetry; apply Permutation_middle].
      destruct Loc as [E|Loc]; [subst; rewrite <- E,term_eqb_refl in Eq; discriminate|exact Loc].
Qed.

Local Definition edit_inst sites l j i :=
  match nm_find (CheckRenew.site_key l j) sites, i with
  | Some gn, Let q A (Check lo hi r al) [p] => Let q A (RenewIf lo hi r al) [p;Tmp gn]
  | _, _ => i end.

Local Lemma edit_cases sites l j i :
  edit_inst sites l j i = i \/
  exists q lo hi r al p gn, i = Let q A (Check lo hi r al) [p] /\
    nm_find (CheckRenew.site_key l j) sites = Some gn /\
    edit_inst sites l j i = Let q A (RenewIf lo hi r al) [p;Tmp gn].
Proof.
  unfold edit_inst. destruct (nm_find _ _) as [gn|] eqn:F; [|auto].
  destruct i as [q k o args| | | | | | | | | |]; try (now left).
  destruct k; try (now left). destruct o; try (now left).
  destruct args as [|p [|]]; try (now left). right; eauto 10.
Qed.

Local Lemma split_prefix {X} (xs ys : list X) :
  split_at (length xs) (xs ++ ys) = Some (xs,ys).
Proof. induction xs; [reflexivity|]. cbn [length app split_at]. now rewrite IHxs. Qed.

Local Lemma block_refined sites guards b :
  guard_refines_block_b b (rewritten_block sites guards b) =
  Some (map gd_name (guard_blocks_for guards (b_label b))).
Proof.
  unfold guard_refines_block_b,rewritten_block. cbn [b_label b_phis b_jump b_insts].
  rewrite !term_eqb_refl,(HalfCheckProof.forall2b_refl _ (fun x => term_eqb_refl (IrTerm.enc_phi x))).
  cbn [andb negb]. set (ds := guard_blocks_for guards (b_label b)).
  assert (Len : forall ins j, length (guarded_insts sites (b_label b) j ins) = length ins).
  { induction ins; cbn [guarded_insts length]; auto. }
  rewrite <- (Len (b_insts b) 0) at 1. rewrite split_prefix.
  assert (Ref : forall ins j, CheckReuse.forall2b guard_refines_inst_b ins (guarded_insts sites (b_label b) j ins) = true).
  { induction ins as [|i ins IH]; intro j; [reflexivity|].
    change (guard_refines_inst_b i (edit_inst sites (b_label b) j i) && CheckReuse.forall2b guard_refines_inst_b ins (guarded_insts sites (b_label b) (j+1) ins) = true).
    rewrite IH,andb_true_r. destruct (edit_cases sites (b_label b) j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)].
    - unfold guard_refines_inst_b. now rewrite term_eqb_refl.
    - unfold guard_refines_inst_b. apply orb_true_iff; right. rewrite !term_eqb_refl,!Z.eqb_refl.
      destruct r,p; cbn; rewrite ?term_eqb_refl,?Z.eqb_refl; reflexivity. }
  rewrite Ref. induction ds as [|gd ds IH]; [reflexivity|].
  cbn [map guard_inst trailing_guards]. now rewrite IH.
Qed.

Local Lemma reads_refined sites l gset ins j extra :
  (forall j gn, nm_find (CheckRenew.site_key l j) sites = Some gn -> nm_mem gn gset = true) ->
  guard_reads_ok_insts gset ins (guarded_insts sites l j ins ++ extra) = true.
Proof.
  intro All. revert j. induction ins as [|i ins IH]; intro j; [reflexivity|].
  change (guard_reads_ok_insts gset (i::ins) (edit_inst sites l j i :: (guarded_insts sites l (j+1) ins ++ extra)) = true).
  cbn [guard_reads_ok_insts]. rewrite IH,andb_true_r.
  destruct (edit_cases sites l j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)].
  - destruct i as [q k o args| | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. destruct o; reflexivity.
  - exact (All j gn F).
Qed.

Local Lemma nodup_test ns : NoDup ns -> no_dups ns = true.
Proof.
  induction 1; [reflexivity|]. cbn [no_dups]. rewrite IHNoDup,andb_true_r,negb_true_iff.
  destruct (Validate.mem x l) eqn:E; [now apply mem_in in E|reflexivity].
Qed.

Local Lemma refinement_by_blocks f sites guards :
  NoDup (map gd_name guards) ->
  Permutation (flat_map (fun b => guard_blocks_for guards (b_label b)) (fn_blocks f)) guards ->
  (forall gd, In gd guards -> nm_mem (gd_name gd) (all_func_names_set f) = false) ->
  (forall l j gn, nm_find (CheckRenew.site_key l j) sites = Some gn -> In gn (map gd_name guards)) ->
  guard_refines_item_b (IFunc f)
    (IFunc (with_blocks f (map (rewritten_block sites guards) (fn_blocks f)))) = true.
Proof.
  intros N Pm Fresh Sites. unfold guard_refines_item_b,with_blocks.
  cbn [fn_name fn_linkage fn_params fn_ret fn_blocks].
  rewrite !term_eqb_refl,length_map,Nat.eqb_refl.
  rewrite (HalfCheckProof.forall2b_refl (fun a b => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b)))
    by (intros [k n]; cbn [fst snd]; rewrite term_eqb_refl; now destruct k).
  cbn [andb negb].
  match goal with |- context [match ?collect (fn_blocks f) _ with _ => _ end] =>
    assert (C : forall bs, collect bs (map (rewritten_block sites guards) bs) =
      Some (map gd_name (flat_map (fun b => guard_blocks_for guards (b_label b)) bs))) end.
  { induction bs as [|b bs IH]; [reflexivity|]. cbn [map flat_map].
    rewrite block_refined,IH,map_app. reflexivity. }
  rewrite C. set (ns := map gd_name (flat_map _ (fn_blocks f))).
  assert (Pn : Permutation ns (map gd_name guards)) by (apply Permutation_map; exact Pm).
  rewrite (nodup_test ns (Permutation_NoDup (Permutation_sym Pn) N)).
  apply andb_true_iff. split.
  - cbn [andb]. apply forallb_forall. intros n K. apply (Permutation_in _ Pn),in_map_iff in K as [gd [<- J]].
    now rewrite Fresh.
  - clearbody ns. clear Pm. induction (fn_blocks f) as [|b bs IH]; [reflexivity|]. cbn [map CheckReuse.forall2b].
    apply andb_true_iff. split; [|exact IH].
    apply reads_refined. intros j gn F. apply names_fold_mem. left.
    exact (Permutation_in _ (Permutation_sym Pn) (Sites _ _ _ F)).
Qed.

Local Lemma guard_identity f : guard_refines_item_b (IFunc f) (IFunc f) = true.
Proof.
  assert (Empty : forall l j ins, guarded_insts nm_empty l j ins = ins).
  { intros l j ins. revert j. induction ins as [|i ins IH]; intros j; [reflexivity|].
    cbn [guarded_insts]. now rewrite nm_find_empty,IH. }
  assert (Eq : with_blocks f (map (rewritten_block nm_empty []) (fn_blocks f)) = f).
  { unfold with_blocks. rewrite map_id_ext by
      (intros b _; unfold rewritten_block; rewrite Empty; cbn [guard_blocks_for filter map];
       rewrite app_nil_r; now destruct b). now destruct f. }
  rewrite <- Eq at 2. apply refinement_by_blocks; try constructor; try contradiction.
  - clear Eq. induction (fn_blocks f); [reflexivity|exact IHl].
  - intros l j gn F. now rewrite nm_find_empty in F.
Qed.

(** The executable refinement checker accepts the output of the guard pass for every input module. *)
Theorem guard_checks_refines_b : forall md,
  guard_refines_module_b md (guard_checks_module md) = true.
Proof.
  unfold guard_refines_module_b,guard_checks_module. induction md as [|it md IH]; [reflexivity|].
  cbn [map CheckReuse.forall2b]. rewrite IH,andb_true_r.
  destruct it as [f| | |]; try apply term_eqb_refl.
  cbn [guard_checks_item]. destruct (function_plan f) as [->|(doms & sites & guards & BD & Nd & Sj & [N [Gs Ss]] & ->)].
  - apply guard_identity.
  - apply refinement_by_blocks; [exact N| |intros gd J; exact (proj1 (proj1 (Gs gd J)))|].
    + apply gather_guards; [now apply PizlonateProof.nodup_names|]. intros gd J.
      destruct (Gs gd J) as (_ & _ & c & _ & _ & _ & Lab & _). exact Lab.
    + intros l j gn F. destruct (Ss l j gn F) as (c & gd & _ & _ & J & <- & _). now apply in_map.
Qed.

(** ## Definition tables *)

(** The validator counts definitions across the whole function. Each
    original instruction retains its destination and class, and each
    appended guard contributes one word definition under a fresh name. *)

Local Definition edited f sites guards :=
  with_blocks f (map (rewritten_block sites guards) (fn_blocks f)).

Local Definition unchanged_shape i t :=
  i = t \/ exists q lo hi r al p gn, i = Let q A (Check lo hi r al) [p] /\
                                     t = Let q A (RenewIf lo hi r al) [p;Tmp gn].

Local Lemma edit_shape sites l j i : unchanged_shape i (edit_inst sites l j i).
Proof. destruct (edit_cases sites l j i) as [->|(? & ? & ? & ? & ? & ? & ? & -> & _ & ->)];
  [now left|right; eauto 10]. Qed.

Local Lemma guarded_shape sites l j ins :
  Forall2 unchanged_shape ins (guarded_insts sites l j ins).
Proof.
  revert j. induction ins as [|i ins IH]; intro j; [constructor|].
  constructor; [apply edit_shape|apply IH].
Qed.

Local Definition def_shape d e := d = e \/ exists i t, d = DInst i /\ e = DInst t /\ unchanged_shape i t.
Local Definition binding_shape (a b : name * def) := fst a = fst b /\ def_shape (snd a) (snd b).

Local Lemma core_defs sites l j ins :
  Forall2 binding_shape
    (flat_map (fun i => map (fun dk => (fst dk,DInst i)) (inst_temp_defs i)) ins)
    (flat_map (fun i => map (fun dk => (fst dk,DInst i)) (inst_temp_defs i)) (guarded_insts sites l j ins)).
Proof.
  induction (guarded_shape sites l j ins) as [|i t xs ys Sh _ IH]; [constructor|].
  cbn [flat_map]. apply Forall2_app; [|exact IH].
  assert (Ds : inst_temp_defs i = inst_temp_defs t) by
    (destruct Sh as [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity).
  rewrite <- Ds. clear Ds. induction (inst_temp_defs i) as [|[n k] rest K]; constructor; auto.
  split; [reflexivity|]. right. exists i,t; auto.
Qed.

Local Lemma core_binding_shape f sites :
  Forall2 binding_shape (all_defs f) (all_defs (edited f sites [])).
Proof.
  unfold all_defs,edited,with_blocks. cbn [fn_params fn_blocks]. apply Forall2_app.
  - apply HalfCheckProof.Forall2_refl. intro x. split; [reflexivity|now left].
  - induction (fn_blocks f) as [|b bs IH]; [constructor|]. cbn [map flat_map].
    apply Forall2_app; [|exact IH]. apply Forall2_app.
    + apply HalfCheckProof.Forall2_refl. intro x. split; [reflexivity|now left].
    + unfold rewritten_block,guard_blocks_for. cbn [b_insts filter map].
      rewrite app_nil_r. apply core_defs.
Qed.

Local Lemma flat_after_map {A B C} (g : B -> list C) (h : A -> B) xs :
  flat_map g (map h xs) = flat_map (fun x => g (h x)) xs.
Proof. induction xs; cbn [map flat_map]; congruence. Qed.

Local Lemma collect_extras {X} sites guards bs (phis : block -> list X) (ins : inst -> list X) :
  Permutation
    (flat_map (fun b => phis b ++ flat_map ins (b_insts (rewritten_block sites guards b))) bs)
    (flat_map (fun b => phis b ++ flat_map ins (b_insts (rewritten_block sites [] b))) bs ++
     flat_map (fun gd => ins (guard_inst gd))
       (flat_map (fun b => guard_blocks_for guards (b_label b)) bs)).
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [flat_map].
  unfold rewritten_block,guard_blocks_for in *. cbn [b_insts filter map] in *. rewrite !flat_map_app,flat_after_map.
  cbn [guard_blocks_for filter flat_map map]. rewrite !app_nil_r.
  repeat rewrite <- app_assoc. apply Permutation_app_head,Permutation_app_head.
  eapply Permutation_trans; [apply Permutation_app_head,IH|].
  repeat rewrite <- app_assoc. apply Permutation_app_swap_app.
Qed.

Local Lemma defs_permute f sites guards :
  Permutation (flat_map (fun b => guard_blocks_for guards (b_label b)) (fn_blocks f)) guards ->
  Permutation (all_defs (edited f sites guards))
    (all_defs (edited f sites []) ++ map (fun gd => (gd_name gd,DInst (guard_inst gd))) guards).
Proof.
  intros Pm. unfold all_defs,edited,with_blocks. cbn [fn_params fn_blocks].
  rewrite <- app_assoc. apply Permutation_app_head. rewrite !flat_after_map.
  eapply Permutation_trans; [apply collect_extras|].
  apply Permutation_app_head.
  replace (map (fun gd => (gd_name gd,DInst (guard_inst gd))) guards)
    with (flat_map (fun gd => map (fun dk => (fst dk,DInst (guard_inst gd))) (inst_temp_defs (guard_inst gd))) guards)
    by (clear Pm; induction guards; [reflexivity|cbn [map flat_map guard_inst inst_temp_defs fst app]; f_equal; exact IHguards]).
  now apply Permutation_flat_map.
Qed.

Local Lemma rows_perm {X} n (xs ys : list (name*X)) :
  Permutation xs ys -> Permutation (CheckReuseProof.rows n xs) (CheckReuseProof.rows n ys).
Proof. intro H. unfold CheckReuseProof.rows. apply Permutation_map. induction H; cbn [filter]; try reflexivity.
  - destruct (name_eqb n (fst x)); auto using perm_skip.
  - destruct (name_eqb n (fst x)),(name_eqb n (fst y)); try reflexivity; apply perm_swap.
  - etransitivity; eassumption. Qed.

Local Lemma rows_shape n xs ys : Forall2 binding_shape xs ys ->
  Forall2 def_shape (CheckReuseProof.rows n xs) (CheckReuseProof.rows n ys).
Proof.
  induction 1 as [|[a d] [b e] xs ys [Eq Sh] _ IH]; [constructor|].
  cbn [fst snd] in Eq,Sh. subst b. unfold CheckReuseProof.rows in *. cbn [filter fst].
  destruct (name_eqb n a); [constructor; assumption|exact IH].
Qed.

Local Lemma row_member {X} n v (ds : list (name*X)) :
  In v (CheckReuseProof.rows n ds) <-> In (n,v) ds.
Proof.
  unfold CheckReuseProof.rows. rewrite in_map_iff. split.
  - intros [[k d] [<- H]]. apply filter_In in H as [H E]. apply term_eqb_eq in E. now subst n.
  - intro H. exists (n,v). split; [reflexivity|]. apply filter_In. split; [exact H|apply term_eqb_refl].
Qed.

Local Lemma only_row_perm {X} (xs ys : list X) :
  Permutation xs ys -> CheckReuseProof.only_row xs = CheckReuseProof.only_row ys.
Proof.
  intro H. pose proof (Permutation_length H) as Len.
  destruct xs as [|a [|a' xs]],ys as [|b [|b' ys]]; try discriminate; try reflexivity.
  apply Permutation_length_1 in H. now inversion H.
Qed.

Local Lemma all_defs_names f n d : In (n,d) (all_defs f) -> nm_mem n (all_func_names_set f) = true.
Proof.
  unfold all_defs. intro H. apply in_app_or in H as [H|H].
  - apply in_map_iff in H as [[k x] [E J]]. injection E as -> _. now apply (all_func_names_set_param f k).
  - apply in_flat_map in H as [b [B H]]. apply in_app_or in H as [H|H].
    + apply in_map_iff in H as [[x k ps] [E J]]. injection E as -> _.
      eapply all_func_names_set_phi; [exact B|exact J|now left].
    + apply in_flat_map in H as [i [J H]]. apply in_map_iff in H as [[x k] [E K]].
      injection E as -> _. eapply all_func_names_set_inst; [exact B|exact J|].
      left. exact (in_map fst _ _ K).
Qed.

Inductive guard_lookup : option def -> option def -> Prop :=
| guard_lookup_same : forall d, guard_lookup d d
| guard_lookup_edit : forall q lo hi r al p gn,
    guard_lookup (Some (DInst (Let q A (Check lo hi r al) [p])))
                 (Some (DInst (Let q A (RenewIf lo hi r al) [p;Tmp gn])))
| guard_lookup_new : forall gd, guard_lookup None (Some (DInst (guard_inst gd))).

Local Lemma unique_rows_shape ds es : Forall2 def_shape ds es ->
  guard_lookup (CheckReuseProof.only_row ds) (CheckReuseProof.only_row es).
Proof.
  destruct 1 as [|d e ds es Sh R]; [constructor|]. destruct R; [|constructor].
  destruct Sh as [->|(i & t & -> & -> & [->|(q & lo & hi & r & al & p & gn & -> & ->)])]; constructor.
Qed.

Local Lemma guard_rows {X} (get : guard_desc -> X) gs n :
  CheckReuseProof.rows n (map (fun gd => (gd_name gd,get gd)) gs) =
    map get (filter (fun gd => name_eqb n (gd_name gd)) gs).
Proof.
  unfold CheckReuseProof.rows. induction gs as [|gd gs IH]; [reflexivity|].
  cbn [map filter fst]. destruct (name_eqb n (gd_name gd)); cbn [map snd]; congruence.
Qed.

Local Lemma filter_no_guard gs n :
  ~ In n (map gd_name gs) -> filter (fun gd => name_eqb n (gd_name gd)) gs = [].
Proof.
  induction gs as [|gd gs IH]; intro H; [reflexivity|].
  cbn [filter]. destruct (name_eqb n (gd_name gd)) eqn:E.
  - apply term_eqb_eq in E. exfalso. apply H. now left.
  - apply IH; intro J; apply H; now right.
Qed.

Local Lemma filter_one_guard gs gd :
  NoDup (map gd_name gs) -> In gd gs ->
  filter (fun d => name_eqb (gd_name gd) (gd_name d)) gs = [gd].
Proof.
  induction gs as [|d gs IH]; [intros _ H; contradiction|]. intros N [<-|J];
    inversion N as [|? ? Ne Nr]; cbn [filter].
  - now rewrite term_eqb_refl,filter_no_guard.
  - destruct (name_eqb (gd_name gd) (gd_name d)) eqn:E; [|now apply IH].
    apply term_eqb_eq in E. exfalso. apply Ne. rewrite <- E. now apply in_map.
Qed.

Local Lemma plan_permutation f doms sites guards :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites guards ->
  Permutation (flat_map (fun b => guard_blocks_for guards (b_label b)) (fn_blocks f)) guards.
Proof.
  intros Nd [_ [Gs _]]. apply gather_guards; [now apply PizlonateProof.nodup_names|].
  intros gd J. destruct (Gs gd J) as (_ & _ & c & _ & _ & _ & Lab & _). exact Lab.
Qed.

Section Definitions.
Variables (f : func) (sites : nmap name) (guards : list guard_desc) (doms : nmap (Z*Z)).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites guards.
Let out := edited f sites guards.
Let generated := map (fun gd => (gd_name gd,DInst (guard_inst gd))) guards.

Local Lemma fresh_in_plan gd : In gd guards -> nm_mem (gd_name gd) (all_func_names_set f) = false.
Proof. intros J. exact (proj1 (proj1 (proj1 (proj2 Plan) gd J))). Qed.

Local Lemma lookup_parts n : lookup n (single_definitions out) =
  CheckReuseProof.only_row (CheckReuseProof.rows n (all_defs (edited f sites [])) ++
                            CheckReuseProof.rows n generated).
Proof.
  rewrite CheckReuseProof.lookup_single, <- CheckReuseProof.rows_app.
  apply only_row_perm,rows_perm,defs_permute. exact (plan_permutation _ _ _ _ Nd Plan).
Qed.

Local Lemma original_lookup_new gd : In gd guards ->
  lookup (gd_name gd) (single_definitions f) = None /\
  lookup (gd_name gd) (single_definitions out) = Some (DInst (guard_inst gd)).
Proof.
  intro J. pose proof (fresh_in_plan gd J) as Fresh.
  assert (Old : CheckReuseProof.rows (gd_name gd) (all_defs f) = []).
  { destruct (CheckReuseProof.rows _ _) as [|d ds] eqn:E; auto. exfalso.
    assert (In d (CheckReuseProof.rows (gd_name gd) (all_defs f))) by (rewrite E; now left).
    apply row_member in H. now rewrite (all_defs_names _ _ _ H) in Fresh. }
  pose proof (rows_shape (gd_name gd) _ _ (core_binding_shape f sites)) as R.
  rewrite Old in R. inversion R. rewrite lookup_parts,CheckReuseProof.lookup_single,Old.
  unfold generated. rewrite guard_rows,filter_one_guard by (exact (proj1 Plan)||exact J).
  match goal with E : [] = CheckReuseProof.rows _ _ |- _ => rewrite <- E end. auto.
Qed.

Local Lemma lookup_original n : ~ In n (map gd_name guards) ->
  guard_lookup (lookup n (single_definitions f)) (lookup n (single_definitions out)).
Proof.
  intros N. rewrite lookup_parts,CheckReuseProof.lookup_single.
  unfold generated. rewrite guard_rows,filter_no_guard by exact N. cbn [map]. rewrite app_nil_r.
  apply unique_rows_shape,rows_shape,core_binding_shape.
Qed.

Local Lemma lookup_edits n :
  guard_lookup (lookup n (single_definitions f)) (lookup n (single_definitions out)).
Proof.
  destruct (in_dec (fun a b => Bool.reflect_dec _ _ (iff_reflect _ _ (iff_sym (name_eqb_true a b))))
    n (map gd_name guards)) as [J|J]; [|now apply lookup_original].
  apply in_map_iff in J as [gd [<- J]]. destruct (original_lookup_new _ J) as [-> ->]. constructor.
Qed.

Local Lemma lookup_known n : nm_mem n (all_func_names_set f) = true ->
  once_has (single_definitions out) n = once_has (single_definitions f) n.
Proof.
  intro H. unfold once_has.
  assert (N : ~ In n (map gd_name guards)).
  { intros J. apply in_map_iff in J as [gd' [<- J]]. pose proof (fresh_in_plan gd' J). congruence. }
  rewrite lookup_parts. unfold generated. rewrite guard_rows,filter_no_guard by exact N.
  cbn [map]. rewrite app_nil_r.
  pose proof (rows_shape n _ _ (core_binding_shape f sites)) as R.
  rewrite CheckReuseProof.lookup_single. destruct R; [reflexivity|]. destruct R; reflexivity.
Qed.
End Definitions.

(** ## Pointer chains and bounds *)

(** The interval analysis follows pointer flights and integer arithmetic.
    A guard adds a word definition with no integer interval. Rewriting its
    reader also preserves the pointer and the bounds of the original check. *)

Local Definition known_value f v :=
  match v with Tmp n => nm_mem n (all_func_names_set f) = true | _ => True end.

Local Lemma known_use f i v :
  (exists b, In b (fn_blocks f) /\ In i (b_insts b)) ->
  (forall n, v = Tmp n -> In n (inst_uses i)) -> known_value f v.
Proof.
  intros [b [B J]] U. destruct v; [|exact I|exact I].
  eapply all_func_names_set_inst; [exact B|exact J|right; auto].
Qed.

Local Lemma chain_typed md f p e :
  CheckReuseProof.body_types md f -> valid_use (temp_defs f) P p = true ->
  In e (guard_chain (single_definitions f) p) -> valid_use (temp_defs f) P (fst e) = true.
Proof.
  intros V. exact (CheckReuseProof.chain_pointers _ _ (CheckReuseProof.query_flight md f V) 64 p 0 0 e).
Qed.

Local Lemma chain_known f p e : known_value f p -> In e (guard_chain (single_definitions f) p) ->
  known_value f (fst e).
Proof.
  apply (CheckReuseProof.chain_pointers _ (known_value f)); intros n dst o args base Found.
  eapply known_use; [eapply CheckReuseProof.once_instruction; exact Found|].
  intros d ->. unfold inst_uses,value_temps. apply in_flat_map. exists (Tmp d).
  split; [apply in_or_app; right; now left|now left].
Qed.

Local Ltac same_term := cbv beta iota zeta; match goal with |- ?a = ?a => reflexivity end.

Section Queries.
Variables (f : func) (sites : nmap name) (guards : list guard_desc) (doms : nmap (Z*Z)).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites guards.
Let once := single_definitions f.
Let later := single_definitions (edited f sites guards).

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
  - unfold guard_inst. destruct (name_eqb (gd_name gd) n && class_eqb W k); reflexivity.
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

Local Lemma first_some_ext_in {X Y} (g h : X -> option Y) xs :
  (forall x, In x xs -> g x = h x) -> first_some g xs = first_some h xs.
Proof.
  induction xs as [|x xs IH]; intro Eq; cbn [first_some]; [reflexivity|].
  rewrite Eq by now left. destruct (h x); [reflexivity|]. apply IH. intros; apply Eq; now right.
Qed.

Local Lemma exact_same e : known_value f (fst e) -> exact_base later e = exact_base once e.
Proof.
  intros K. destruct e as [[n| |] [a b]]; try reflexivity. unfold exact_base.
  unfold later,once. now rewrite (lookup_known _ _ _ _ Nd Plan n K).
Qed.

Local Lemma distance_same p b : known_value f p -> pointer_distance later p b = pointer_distance once p b.
Proof.
  intro K. unfold pointer_distance. rewrite !chain_same.
  apply first_some_ext_in. intros e J. now rewrite exact_same by (eapply chain_known; eassumption).
Qed.

Local Opaque pointer_distance.

Local Lemma span_lookup n d lo hi base : lookup n once = Some (DInst (Let d W (SpanTest lo hi) [Tmp base])) ->
  lookup n later = Some (DInst (Let d W (SpanTest lo hi) [Tmp base])).
Proof.
  intro H. pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  rewrite H in E. now inversion E.
Qed.

Local Lemma guard_same p gn lo hi : known_value f gn ->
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
  assert (Kb : known_value f (Tmp base)).
  { eapply known_use; [apply CheckReuseProof.once_instruction with (n:=n); symmetry; exact Q|].
    intros z E. injection E as <-. now left. }
  rewrite chain_same. unfold later,once. now rewrite (lookup_known _ _ _ _ Nd Plan base Kb).
Qed.

Local Lemma limit_same p u lo hi : limit_covers later p u lo hi = limit_covers once p u lo hi.
Proof.
  destruct u as [n| |]; [|reflexivity|reflexivity]. unfold limit_covers.
  pose proof (lookup_edits _ _ _ _ Nd Plan n) as E. fold once later in E.
  remember (lookup n once) as a eqn:Q in E |- *. remember (lookup n later) as b in E |- *.
  destruct E as [d| |]; [|reflexivity|reflexivity].
  destruct d as [[|ph|[dst k o args| | | | | | | | | |]]|]; try same_term.
  destruct k; try same_term. destruct o; try same_term.
  destruct args as [|[base| |] [|]]; try same_term.
  assert (Kb : known_value f (Tmp base)).
  { eapply known_use; [apply CheckReuseProof.once_instruction with (n:=n); symmetry; exact Q|].
    intros z E. injection E as <-. now left. }
  rewrite lower_same. unfold later,once. now rewrite (lookup_known _ _ _ _ Nd Plan base Kb).
Qed.

Local Lemma renewable_same rs p lo hi al ql qh : known_value f p ->
  hull_renewable rs later p lo hi al ql qh = hull_renewable rs once p lo hi al ql qh.
Proof.
  intros K. unfold hull_renewable. destruct ql as [nl| |],qh as [nh| |]; try same_term.
  destruct (lookup nl rs) as [[[[pl ll] hl] al1]|]; try same_term.
  destruct (lookup nh rs) as [[[[ph lh] hh] al2]|]; try same_term.
  now rewrite !distance_same.
Qed.

Local Lemma covered_same i q p lo al live :
  (forall fa, In fa live -> known_value f (f_p fa)) ->
  hull_covered i q p lo al live later = hull_covered i q p lo al live once.
Proof.
  intros K. unfold hull_covered. destruct (raw_access i) as [[[[q' t] off] r]|]; [|reflexivity].
  destruct (access_size_align t) as [size aln].
  match goal with |- context [flat_map ?g live] =>
    match goal with |- _ = ?rhs => match rhs with context [flat_map ?h live] =>
      replace (flat_map g live) with (flat_map h live); [reflexivity|] end end end.
  apply flat_map_ext_in. intros fa J. now rewrite distance_same by auto.
Qed.
End Queries.

Local Opaque guard_chain pointer_distance offset_interval lower_chain guard_covers
  limit_covers hull_covered hull_renewable.

(** ## Module signatures and structural checks *)

(** A call in another function can depend on the callee's signature and
    variadic status. The pass preserves both. The same instruction
    comparisons also preserve the validator's checks for direct calls,
    stack objects, and proof classes. *)

Local Lemma flat_edited {X} (get : inst -> list X) sites l j ins :
  (forall i t, unchanged_shape i t -> get t = get i) ->
  flat_map get (guarded_insts sites l j ins) = flat_map get ins.
Proof.
  intros Same. induction (guarded_shape sites l j ins) as [|x y xs ys H Rel IHForall2]; cbn [flat_map]; [reflexivity|].
  now rewrite (Same _ _ H),IHForall2.
Qed.

Local Lemma inst_test sites gs b (test : inst -> bool) :
  (forall i t, unchanged_shape i t -> test t = test i) ->
  (forall gd, test (guard_inst gd) = false) ->
  existsb test (b_insts (rewritten_block sites gs b)) = existsb test (b_insts b).
Proof.
  intros Sh Extra. unfold rewritten_block; cbn [b_insts]. rewrite existsb_app.
  assert (A : forall ds, existsb test (map guard_inst ds) = false).
  { induction ds; [reflexivity|]. cbn [map existsb]. now rewrite Extra,IHds. }
  rewrite A,orb_false_r. induction (guarded_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2];
    cbn [existsb]; [reflexivity|]. now rewrite (Sh _ _ H),IHForall2.
Qed.

Local Lemma inst_all sites gs b (test : inst -> bool) :
  (forall i t, unchanged_shape i t -> test t = test i) ->
  (forall gd, test (guard_inst gd) = true) ->
  forallb test (b_insts (rewritten_block sites gs b)) = forallb test (b_insts b).
Proof.
  intros Sh Extra. unfold rewritten_block; cbn [b_insts]. rewrite forallb_app.
  assert (A : forall ds, forallb test (map guard_inst ds) = true).
  { induction ds; [reflexivity|]. cbn [map forallb]. now rewrite Extra,IHds. }
  rewrite A,andb_true_r. induction (guarded_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2];
    cbn [forallb]; [reflexivity|]. now rewrite (Sh _ _ H),IHForall2.
Qed.

Local Ltac on_shape := intros i t [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; reflexivity.

Local Lemma exists_map_blocks {A B} (p : B -> bool) (g : A -> B) (q : A -> bool) xs :
  (forall x, In x xs -> p (g x) = q x) -> existsb p (map g xs) = existsb q xs.
Proof.
  induction xs; intros E; cbn [map existsb]; [reflexivity|].
  rewrite (E _ (or_introl eq_refl)),IHxs; [reflexivity|intros; apply E; now right].
Qed.

Local Lemma forall_map_blocks {A B} (p : B -> bool) (g : A -> B) (q : A -> bool) xs :
  (forall x, In x xs -> p (g x) = q x) -> forallb p (map g xs) = forallb q xs.
Proof.
  induction xs; intros E; cbn [map forallb]; [reflexivity|].
  rewrite (E _ (or_introl eq_refl)),IHxs; [reflexivity|intros; apply E; now right].
Qed.

Local Lemma edited_variadic f sites gs : variadic_func (edited f sites gs) = variadic_func f.
Proof. unfold variadic_func. f_equal. apply exists_map_blocks. intros b _. apply inst_test; [on_shape|reflexivity]. Qed.

Local Lemma edited_setjmp f sites gs : setjmp_func (edited f sites gs) = setjmp_func f.
Proof. unfold setjmp_func. apply exists_map_blocks. intros b _. apply inst_test; [on_shape|reflexivity]. Qed.

Local Lemma edited_calls f sites gs n : calls_global (IFunc (edited f sites gs)) n = calls_global (IFunc f) n.
Proof. unfold calls_global. apply exists_map_blocks. intros b _. apply inst_test; [on_shape|reflexivity]. Qed.

Local Lemma edited_extended f sites gs : extended_crosses (edited f sites gs) = extended_crosses f.
Proof.
  unfold extended_crosses. cbv zeta. f_equal. apply exists_map_blocks. intros b _. f_equal.
  apply inst_test; [on_shape|reflexivity].
Qed.

Local Lemma edited_proof_classes f sites gs : proof_class_defs (edited f sites gs) = proof_class_defs f.
Proof.
  unfold proof_class_defs. f_equal. apply forall_map_blocks. intros b _. f_equal.
  apply inst_all; [on_shape|reflexivity].
Qed.

Local Definition checked_body f := existsb (fun b =>
  existsb checked_inst (b_insts b) || checked_jump (b_jump b)) (fn_blocks f).

Local Lemma checked_original f sites gs doms : plan_for f doms sites gs ->
  checked_body (edited f sites gs) = checked_body f.
Proof.
  intros Plan. destruct gs as [|gd gs].
  - unfold checked_body. apply exists_map_blocks. intros b _. f_equal.
    unfold rewritten_block. cbn [b_insts guard_blocks_for map filter]. rewrite app_nil_r.
    induction (guarded_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2]; cbn [existsb]; [reflexivity|].
    destruct H as [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; now rewrite IHForall2.
  - destruct (proj1 (proj2 Plan) gd (or_introl eq_refl)) as (_ & _ & c & _ & Src & _).
    destruct Src as (b & pre & q & hi & r & al & p & post & lp & olo & ohi & B & E & _).
    assert (Checked : existsb checked_inst (b_insts b) = true).
    { apply existsb_exists. exists (Let q A (Check 0 hi r al) [p]).
      split; [rewrite E; apply in_or_app; right; now left|reflexivity]. }
    transitivity true; [|symmetry]; unfold checked_body; apply existsb_exists.
    + exists (rewritten_block sites (gd::gs) b). split; [now apply in_map|].
      apply orb_true_iff. left. unfold rewritten_block. cbn [b_insts]. rewrite existsb_app.
      apply orb_true_iff; left. clear E. revert Checked. induction (guarded_shape sites (b_label b) 0 (b_insts b)) as [|x y xs ys H Rel IHForall2];
        cbn [existsb]; [auto|]. destruct H as [->|(? & ? & ? & ? & ? & ? & ? & -> & ->)];
        [destruct (checked_inst y); auto|reflexivity].
    + exists b. rewrite Checked. auto.
Qed.

Local Lemma public_function f :
  let g := guard_checks_func f in fn_name g = fn_name f /\ fn_linkage g = fn_linkage f /\
  fn_params g = fn_params f /\ fn_ret g = fn_ret f /\ variadic_func g = variadic_func f /\
  (forall n, calls_global (IFunc g) n = calls_global (IFunc f) n) /\ checked_body g = checked_body f.
Proof.
  destruct (function_plan f) as [->|(doms & sites & gs & BD & Nd & Sj & Plan & ->)];
    [repeat split|]. repeat split; [apply edited_variadic|apply edited_calls|exact (checked_original _ _ _ _ Plan)].
Qed.

Local Lemma module_queries md n :
  let out := guard_checks_module md in
  (direct_sig n out = direct_sig n md /\ find_alias n out = find_alias n md) /\
  init_entry_named out n = init_entry_named md n /\
  first_func_linkage n out = first_func_linkage n md /\ first_data_linkage n out = first_data_linkage n md.
Proof.
  unfold guard_checks_module,init_entry_named. induction md as [|it md IH]; [repeat split|].
  destruct IH as ([Sig Alias] & Init & F & D). destruct it as [f| | |];
    cbn [map guard_checks_item direct_sig find_alias existsb first_func_linkage first_data_linkage].
  1: { destruct (public_function f) as (N & K & P0 & R & Va & _).
    rewrite N,K,P0,R,Va,Sig,Alias,Init,F,D. repeat split. }
  all: rewrite ?Sig,?Alias,?Init,?F,?D; repeat split.
Qed.

Local Lemma local_global_same md n : local_global (guard_checks_module md) n = local_global md n.
Proof. destruct (module_queries md n) as (_ & _ & F & D). unfold local_global. now rewrite F,D. Qed.

Local Lemma module_checked_same md : module_checked (guard_checks_module md) = module_checked md.
Proof.
  unfold module_checked,guard_checks_module. apply exists_map_blocks. intros [f| | |] _; try reflexivity.
  exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (public_function f))))))).
Qed.

Local Lemma module_names_same md : unique_names (guard_checks_module md) = unique_names md.
Proof.
  unfold unique_names,guard_checks_module. match goal with |- context [fold_left ?s _ _] =>
    enough (H : forall a, fold_left s (map guard_checks_item md) a = fold_left s md a) by now rewrite H end.
  induction md as [|it md IH]; intro a; [reflexivity|].
  cbn [map fold_left]. rewrite IH. f_equal. destruct a as [m|]; [|reflexivity].
  destruct it as [f| | |]; try reflexivity. cbn [guard_checks_item Validate.defined_name].
  now rewrite (proj1 (public_function f)).
Qed.

Local Lemma module_calls_same md n seen :
  let test := fun it => match item_name it with Some g => negb (name_eqb g n) && calls_global it n | None => false end in
  existsb test (first_funcs seen (guard_checks_module md)) = existsb test (first_funcs seen md).
Proof.
  intros test. unfold guard_checks_module. revert seen. induction md as [|it md IH]; intros seen; [reflexivity|].
  destruct it as [f| | |]; cbn [map guard_checks_item first_funcs]; try apply IH.
  - destruct (public_function f) as (N & _ & _ & _ & _ & Calls & _).
    rewrite N. destruct (Validate.mem (fn_name f) seen); [apply IH|].
    cbn [existsb test item_name]. now rewrite N, Calls, IH.
  - destruct (Validate.mem _ seen); [apply IH|]. cbn [existsb]. now rewrite IH.
Qed.

Local Lemma data_same md n lk a its : valid_data (guard_checks_module md) n lk a its = valid_data md n lk a its.
Proof.
  pose proof (module_queries md) as Q.
  unfold valid_data,data_names_ok,func_named,local_global.
  assert (Items : forallb (fun it => match it with Sym s _ => negb (init_entry_named (guard_checks_module md) s) | _ => true end) its =
                  forallb (fun it => match it with Sym s _ => negb (init_entry_named md s) | _ => true end) its).
  { apply PizlonateProof.forallb_same. intros it _. destruct it; try reflexivity. now rewrite (proj1 (proj2 (Q _))). }
  rewrite Items. destruct lk; try reflexivity.
  all: try (rewrite (proj1 (proj2 (proj2 (Q n)))), (proj2 (proj2 (proj2 (Q n)))); reflexivity).
  destruct its as [|it [|next rest]]; try reflexivity. destruct it; try reflexivity.
  now rewrite (proj1 (proj2 (proj2 (Q _)))).
Qed.

Local Lemma alias_same md n lk tg : valid_alias (guard_checks_module md) n lk tg = valid_alias md n lk tg.
Proof.
  unfold valid_alias,func_named,data_named. rewrite module_calls_same.
  destruct (module_queries md n) as (_ & _ & Fn & Dn).
  destruct (module_queries md tg) as (_ & _ & Ft & Dt). now rewrite Fn,Dn,Ft,Dt.
Qed.

Local Lemma flat_block_observation {X} (get : inst -> list X) sites gs b :
  (forall i t, unchanged_shape i t -> get t = get i) ->
  (forall gd, get (guard_inst gd) = []) ->
  flat_map get (b_insts (rewritten_block sites gs b)) = flat_map get (b_insts b).
Proof.
  intros Sh Extra. unfold rewritten_block; cbn [b_insts]. rewrite flat_map_app,flat_edited by exact Sh.
  rewrite flat_after_map. replace (flat_map _ (guard_blocks_for gs (b_label b))) with (@nil X);
    [apply app_nil_r|]. induction (guard_blocks_for gs (b_label b)); cbn [flat_map]; [reflexivity|].
  now rewrite Extra, <- IHl.
Qed.

Local Lemma class_permutation f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  Permutation (temp_defs (edited f sites gs)) (temp_defs f ++ map (fun gd => (gd_name gd,W)) gs).
Proof.
  intros Nd Plan. pose proof (plan_permutation _ _ _ _ Nd Plan) as Pm.
  unfold temp_defs,edited,with_blocks. cbn [fn_params fn_blocks].
  rewrite flat_after_map, <- app_assoc. apply Permutation_app_head.
  eapply Permutation_trans; [apply collect_extras|]. apply Permutation_app.
  - apply Permutation_refl'. apply flat_map_ext_in. intros b _. f_equal.
    unfold rewritten_block; cbn [b_insts guard_blocks_for map filter]. rewrite app_nil_r.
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
  (forall gd, In gd gs -> lookup (gd_name gd) (temp_defs out) = Some W).
Proof.
  intros Nd Plan Tc out. pose proof (class_permutation _ _ _ _ Nd Plan) as Pm. fold out in Pm.
  assert (Sep : forall gd k, In gd gs -> ~ In (gd_name gd,k) (temp_defs f)).
  { intros gd k J H. assert (K := in_map fst _ _ H).
    rewrite <- CheckReuseProof.definition_keys in K. apply in_map_iff in K as [[n d] [Eq K]].
    cbn [fst] in Eq. subst n. pose proof (all_defs_names _ _ _ K).
    pose proof (fresh_in_plan _ _ _ _ Plan gd J). congruence. }
  assert (Members : forall n k, In (n,k) (temp_defs out) <->
     In (n,k) (temp_defs f) \/ exists gd, In gd gs /\ gd_name gd = n /\ k = W).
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

Local Definition pos {X} (xs : list X) := Z.of_nat (length xs).

Local Lemma rewrite_split sites l pre i rest j :
  guarded_insts sites l j (pre ++ i :: rest) =
    guarded_insts sites l j pre ++ edit_inst sites l (j + pos pre) i ::
      guarded_insts sites l (j + pos pre + 1) rest.
Proof.
  revert j. induction pre as [|a pre IH]; intro j; cbn [guarded_insts app].
  - unfold pos. cbn [length]. now rewrite Z.add_0_r.
  - unfold pos. cbn [length]. rewrite IH. unfold pos. replace (j+1+Z.of_nat (length pre))
      with (j+Z.of_nat (S (length pre))) by lia. reflexivity.
Qed.

Local Lemma rewrite_length sites l j ins : length (guarded_insts sites l j ins) = length ins.
Proof. revert j. induction ins; intros; cbn [length guarded_insts]; auto. Qed.

Local Lemma valid_base md f doms c : CheckReuseProof.body_types md f ->
  source_candidate f doms c -> valid_use (temp_defs f) P (Tmp (gc_base c)) = true.
Proof.
  intros V (b & pre & q & hi & r & al & p & post & lp & lo & hi' &
    B & E & _ & _ & _ & _ & _ & _ & _ & _ & Base & _).
  pose proof (V b (Let q A (Check 0 hi r al) [p]) B ltac:(rewrite E; apply in_or_app; right; now left)) as T.
  cbn [valid_inst op_arg_classes combine forallb fst snd length andb] in T.
  repeat rewrite andb_true_iff in T.
  apply guard_base_spec in Base as [_ [_ Find]]. apply HalfCheckProof.first_some_spec in Find
    as [[v ofs] [J Find]]. cbn [fst snd] in Find.
  destruct (value_eqb v (Tmp (gc_base c))) eqn:Val; [|discriminate].
  destruct v; try discriminate. apply term_eqb_eq in Val. subst.
  exact (chain_typed md f p (Tmp (gc_base c),ofs) V (proj1 (proj2 (proj2 T))) J).
Qed.

Local Lemma cfg_edited sites gs bs :
  func_cfg (map (rewritten_block sites gs) bs) = func_cfg bs.
Proof.
  destruct bs as [|b bs]; [reflexivity|].
  unfold func_cfg. cbn [map]. change (rewritten_block sites gs b :: map (rewritten_block sites gs) bs)
    with (map (rewritten_block sites gs) (b :: bs)).
  now rewrite !map_map,flat_after_map.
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
  forallb (valid_block (guard_checks_module md) out (temp_defs out)) (fn_blocks out) = true.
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
          forallb (valid_inst (guard_checks_module md) (temp_defs out)) (guarded_insts sites (b_label b) j ins) = true).
      { induction ins as [|i ins IH]; intros j V0; [reflexivity|]. apply andb_true_iff in V0 as [Vi Rest].
        apply andb_true_iff. split; [|now apply IH].
        pose proof (PizlonateEvidenceProof.valid_inst_mono _ _ _ _ i
          (func_sig_ext _ _ (fun n => proj1 (module_queries md n))) (fun n => proj1 (proj2 (module_queries md n))) Ext Vi) as VT.
        change (valid_inst (guard_checks_module md) (temp_defs out) (edit_inst sites (b_label b) j i) = true).
        destruct (edit_cases sites (b_label b) j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)];
          [exact VT|]. destruct (proj2 (proj2 Plan) _ _ _ F) as (c & gd & _ & _ & Gd & <- & _).
        cbn [valid_inst op_arg_classes combine forallb snd fst length andb] in VT |- *.
        assert (Use : valid_use (temp_defs out) W (Tmp (gd_name gd)) = true)
          by (unfold valid_use; now rewrite New).
        rewrite Use. exact VT. }
      now apply Scan.
    + apply forallb_forall. intros t J. apply in_map_iff in J as [gd [<- J]].
      apply filter_In in J as [Gd _]. destruct (proj1 (proj2 Plan) _ Gd) as [_ [Fit [c [Base [Src _]]]]].
      cbn [guard_inst valid_inst op_arg_classes combine forallb fst snd length andb op_result_ok class_eqb Nat.eqb]. change (valid_op (SpanTest (gd_lo gd) (gd_hi gd))) with (span_fits (gd_lo gd) (gd_hi gd)).
      rewrite Fit,Base. cbn [andb]. rewrite andb_true_r. eapply PizlonateEvidenceProof.valid_use_mono; [exact Ext|].
      eapply valid_base; eauto.
  - eapply (PizlonateProof.valid_jump_mono f out); [reflexivity| |exact Ext|exact Jump].
    unfold labels,out,edited,with_blocks. cbn [fn_blocks]. now rewrite map_map.
Qed.

(** ## Definition sites *)

(** A guard reads its base at the end of its placement block. A base
    defined in that block is already available there because every
    original definition comes before the appended instructions. *)

Local Lemma same_label {X} (label : X -> name) xs a b : NoDup (map label xs) ->
  In a xs -> In b xs -> label a = label b -> a = b.
Proof.
  induction xs as [|x xs IH]; [intros _ H; contradiction|]. intros N A B E.
  inversion N as [|? ? Ab Tail]. destruct A as [<-|A],B as [<-|B]; auto;
    exfalso; apply Ab; [rewrite E|rewrite <- E]; now apply in_map.
Qed.

Local Lemma prefix_index {X} (a b : list X) x y s t :
  a ++ x::s = b ++ y::t -> pos a = pos b -> x = y.
Proof.
  unfold pos. intros E L. assert (length a = length b) by lia.
  pose proof (f_equal (fun xs => nth_error xs (length a)) E) as J.
  cbv beta in J. rewrite nth_error_app2, Nat.sub_diag in J by lia.
  rewrite nth_error_app2 in J by lia. replace (length a - length b)%nat with O in J by lia. now injection J.
Qed.

Local Definition at_name f n s :=
  PizlonateProof.located b_label b_phis b_insts inst_temp_defs (fn_params f) (fn_blocks f) n s.

Local Lemma use_position f doms l j n :
  dominated_use (temp_sites f) doms l j n = true <->
  exists s, at_name f n s /\ site_dominates doms l j s = true.
Proof.
  unfold dominated_use,at_name. split.
  - destruct (nm_find n (temp_sites f)) as [ss|] eqn:F; [|discriminate].
    intros H. apply existsb_exists in H as [s [J H]]. exists s. split; [|exact H].
    apply PizlonateProof.site_members. exists ss. auto.
  - intros [s [S0 D]]. apply PizlonateProof.site_members in S0 as [ss [F J]].
    change (nm_find n (temp_sites f) = Some ss) in F. rewrite F. apply existsb_exists. eauto.
Qed.

Local Lemma edit_defs sites l j i : inst_temp_defs (edit_inst sites l j i) = inst_temp_defs i.
Proof. destruct (edit_cases sites l j i) as [->|(? & ? & ? & ? & ? & ? & ? & -> & _ & ->)]; reflexivity. Qed.

Local Lemma keep_position f sites gs n s : at_name f n s -> at_name (edited f sites gs) n s.
Proof.
  unfold at_name,PizlonateProof.located. intros [H|(b & B & [Ph|(pre & i & rest & k & E & Def & ->)])].
  - now left.
  - right. exists (rewritten_block sites gs b). split; [now apply in_map|]. now left.
  - right. exists (rewritten_block sites gs b). split; [now apply in_map|]. right.
    exists (guarded_insts sites (b_label b) 0 pre),(edit_inst sites (b_label b) (pos pre) i),
      (guarded_insts sites (b_label b) (pos pre+1) rest ++ map guard_inst (guard_blocks_for gs (b_label b))),k.
    unfold rewritten_block; cbn [b_label b_insts]. rewrite E,rewrite_split,Z.add_0_l, <- app_assoc,edit_defs.
    unfold PizlonateProof.pos. rewrite rewrite_length. auto.
Qed.

Local Lemma keep_use f sites gs doms l j j' n : j <= j' ->
  dominated_use (temp_sites f) doms l j n = true ->
  dominated_use (temp_sites (edited f sites gs)) doms l j' n = true.
Proof.
  intros Le U. apply use_position in U as [s [S0 D]]. apply use_position. exists s.
  split; [now apply keep_position|]. destruct s as [|d i]; [reflexivity|]. cbn [site_dominates] in *.
  destruct (name_eqb d l); [apply Z.ltb_lt in D; apply Z.ltb_lt; lia|exact D].
Qed.

Local Lemma guard_position f sites gs gd :
  In gd gs -> In (gd_place gd) (map b_label (fn_blocks f)) ->
  exists j, at_name (edited f sites gs) (gd_name gd) (SAt (gd_place gd) j).
Proof.
  intros J B. apply in_map_iff in B as [b [Lab B]].
  assert (In gd (guard_blocks_for gs (b_label b))) by (apply filter_In; rewrite Lab,term_eqb_refl; auto).
  apply in_split in H as [pre [rest E]].
  set (prefix := guarded_insts sites (b_label b) 0 (b_insts b) ++ map guard_inst pre).
  exists (pos prefix). right. exists (rewritten_block sites gs b). split; [now apply in_map|].
  right. exists prefix,(guard_inst gd),(map guard_inst rest),W.
  unfold prefix,rewritten_block. cbn [b_label b_insts]. rewrite E,map_app, <- app_assoc,Lab.
  split; [reflexivity|]. split; [now left|reflexivity].
Qed.

Local Lemma definition_in_block f n dl : nm_find n (build_def_blocks (fn_blocks f)) = Some dl ->
  exists b j, In b (fn_blocks f) /\ b_label b = dl /\ j < pos (b_insts b) /\ at_name f n (SAt dl j).
Proof.
  intro F. apply def_block_origin in F as [b [B [<- Site]]].
  destruct Site as [[[dst k ps] [Ph ->]]|[i [k [J K]]]].
  - exists b,(-1). split; [exact B|]. split; [reflexivity|]. split; [unfold pos; lia|].
    right. exists b. split; [exact B|]. left; split; [reflexivity|eauto].
  - apply in_split in J as [pre [post E]]. exists b,(pos pre). split; [exact B|].
    split; [reflexivity|]. split; [rewrite E; unfold pos; rewrite length_app; cbn [length]; lia|].
    right. exists b. split; [exact B|]. right. exists pre,i,post,k. auto.
Qed.

Local Lemma parameter_site f n : lookup n (single_definitions f) = Some DParam -> at_name f n SParam.
Proof.
  intro F. apply PizlonateProof.lookup_member,filter_In in F as [F _].
  apply in_app_or in F as [F|F].
  - apply in_map_iff in F as [[k d] [E J]]. injection E as <-. left. split; eauto.
  - apply in_flat_map in F as [b [_ F]]. apply in_app_or in F as [F|F].
    + apply in_map_iff in F as [[d k vs] [E _]]. discriminate.
    + apply in_flat_map in F as [i [_ F]]. apply in_map_iff in F as [dk [E _]]. discriminate.
Qed.

Local Lemma span_use f doms sites gs b gd j :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  In b (fn_blocks f) -> In gd gs -> gd_place gd = b_label b -> pos (b_insts b) <= j ->
  dominated_use (temp_sites (edited f sites gs)) doms (b_label b) j (gd_base gd) = true.
Proof.
  intros Nd Plan B J Place Le. destruct (proj1 (proj2 Plan) gd J) as (_ & _ & c & Base & Src & _ & _ & _ & Avail).
  destruct Src as (blk & pre & q & hi & r & al & p & post & lp & lo & hi' & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & GB & _).
  apply guard_base_spec in GB as [_ [[Par|[dl [Dl _]]] _]]. all: rewrite Base; apply use_position.
  - exists SParam. split; [apply keep_position; now apply parameter_site|reflexivity].
  - destruct (definition_in_block _ _ _ Dl) as (b0 & i & B0 & Lab & Lt & S0).
    exists (SAt dl i). split; [now apply keep_position|]. cbn [site_dominates].
    destruct (name_eqb dl (b_label b)) eqn:E; [|rewrite <- Place; now apply Avail].
    apply term_eqb_eq in E. assert (b0 = b) by
      (eapply same_label; [apply PizlonateProof.nodup_names; exact Nd|exact B0|exact B|congruence]).
    subst b0. apply Z.ltb_lt. lia.
Qed.

Local Lemma guard_read_use f doms sites gs l j gn :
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
  assert (N : gd_place gd <> l).
  { intros E. rewrite E in Xh. pose proof (dom_antisym _ _ _ BD _ _ Xh Hl) as Eq.
    rewrite <- Eq in Dh. rewrite E in X. apply Ne. rewrite <- Eq. exact (dom_antisym _ _ _ BD _ _ Dh X). }
  rewrite <- Bs in Blk. destruct (guard_position f sites _ _ J Blk) as [k S0].
  apply use_position. exists (SAt (gd_place gd) k). split; [exact S0|].
  cbn [site_dominates]. now rewrite (proj2 (name_eqb_false _ _) N).
Qed.

Local Lemma rewritten_uses sites l j i n : In n (inst_uses (edit_inst sites l j i)) ->
  In n (inst_uses i) \/ nm_find (CheckRenew.site_key l j) sites = Some n.
Proof.
  destruct (edit_cases sites l j i) as [->|(q & lo & hi & r & al & p & gn & -> & F & ->)]; [auto|].
  cbn [inst_uses]. rewrite !CheckReuseProof.temps_operand. cbn [In]. intuition congruence.
Qed.

Local Lemma output_pos sites gs b : pos (b_insts b) <= pos (b_insts (rewritten_block sites gs b)).
Proof. unfold pos,rewritten_block. cbn [b_insts]. rewrite length_app,rewrite_length. lia. Qed.

Local Lemma output_at sites gs b pre i post :
  b_insts (rewritten_block sites gs b) = pre ++ i::post ->
  (exists left x right, b_insts b = left ++ x::right /\ pos pre = pos left /\
                        i = edit_inst sites (b_label b) (pos left) x) \/
  (exists gd, In gd (guard_blocks_for gs (b_label b)) /\ i = guard_inst gd /\ pos (b_insts b) <= pos pre).
Proof.
  unfold rewritten_block; cbn [b_insts]. intro E.
  set (ins := b_insts b) in *. destruct (lt_dec (length pre) (length ins)) as [Lt|Ge].
  - destruct (nth_error ins (length pre)) as [x|] eqn:Ix; [|apply nth_error_None in Ix; lia].
    apply nth_error_split in Ix as [left [right [Ins Len]]]. left. exists left,x,right.
    split; [exact Ins|]. split; [unfold pos; lia|].
    rewrite Ins,rewrite_split,Z.add_0_l, <- app_assoc in E. symmetry.
    eapply prefix_index; [exact E|unfold pos; rewrite rewrite_length; lia].
  - right. assert (J : In i (map guard_inst (guard_blocks_for gs (b_label b)))).
    { pose proof (f_equal (fun xs => nth_error xs (length pre)) E) as H.
      cbv beta in H. rewrite !nth_error_app2 in H by (rewrite ?rewrite_length; lia).
      rewrite Nat.sub_diag in H. eapply nth_error_In. exact H. }
    apply in_map_iff in J as [gd [<- J]]. exists gd. split; [exact J|]. split; [reflexivity|unfold pos; lia].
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
    + intros pre i post n E Read. rewrite Z.add_0_l. change (PizlonateProof.pos pre) with (pos pre).
      destruct (output_at _ _ _ _ _ _ E) as [(left & x & right & Ins & Sz & ->)|(gd & J & -> & Le)].
      * rewrite Sz. apply rewritten_uses in Read as [Read|F].
        -- specialize (Body _ _ _ _ Ins Read). rewrite Z.add_0_l in Body.
           eapply keep_use; [apply Z.le_refl|exact Body].
        -- exact (guard_read_use _ _ _ _ _ _ _ BD Plan F).
      * destruct Read as [<-|[]]. apply filter_In in J as [J Place]. apply term_eqb_eq in Place.
        exact (span_use _ _ _ _ _ _ _ Nd Plan B J Place Le).
    + intros n Read. specialize (End n Read). rewrite Z.add_0_l in End |- *.
      eapply keep_use; [apply output_pos|exact End].
  - rewrite forallb_forall in Ph |- *. intros [d k ps] J. specialize (Ph (Phi d k ps) J).
    unfold PizlonateProof.phi_uses_ok in *. rewrite forallb_forall in Ph |- *.
    intros [l v] Pair. specialize (Ph _ Pair). cbn [fst snd] in *.
    destruct v as [n| |]; [|reflexivity|reflexivity]. destruct (is_reachable doms l); [|reflexivity].
    pose proof (PizlonateProof.ends_pair b_label (fun b => pos (b_insts b))
      (fun b => pos (b_insts (rewritten_block sites gs b)))) as Ends.
    specialize (Ends (fn_blocks f) l). cbv zeta in Ends.
    change (fun b => (b_label (rewritten_block sites gs b),PizlonateProof.pos (b_insts (rewritten_block sites gs b))))
      with (fun b => (b_label b,pos (b_insts (rewritten_block sites gs b)))).
    change (@PizlonateProof.pos inst) with (@pos inst) in Ph.
    destruct (nm_find l (nm_of_list (map (fun b => (b_label b,pos (b_insts b))) (fn_blocks f)))) as [x|];
    destruct (nm_find l (nm_of_list (map (fun b => (b_label b,pos (b_insts (rewritten_block sites gs b)))) (fn_blocks f)))) as [y|];
      try contradiction; try reflexivity.
    destruct Ends as (z & Jz & <- & -> & ->). eapply keep_use; [apply output_pos|exact Ph].
Qed.

Local Lemma block_flat_map {X} (get : inst -> list X) f sites gs :
  (forall i t, unchanged_shape i t -> get t = get i) ->
  (forall gd, get (guard_inst gd) = []) ->
  flat_map (fun b => flat_map get (b_insts b)) (fn_blocks (edited f sites gs)) =
  flat_map (fun b => flat_map get (b_insts b)) (fn_blocks f).
Proof. intros Sh Extra. unfold edited,with_blocks; cbn [fn_blocks].
  rewrite flat_after_map. apply flat_map_ext_in. intros b _. now apply flat_block_observation.
Qed.

Local Lemma declarations_same b sites gs :
  PizlonateProof.declares PizlonateProof.alloc (b_insts (rewritten_block sites gs b)) =
  PizlonateProof.declares PizlonateProof.alloc (b_insts b).
Proof.
  unfold PizlonateProof.declares,rewritten_block; cbn [b_insts].
  match goal with |- flat_map ?get _ = _ =>
    enough (H : forall ins ds j start, flat_map get (PizlonateProof.numbered j
        (guarded_insts sites (b_label b) start ins ++ map guard_inst ds)) =
        flat_map get (PizlonateProof.numbered j ins)) by apply H end.
  intros ins ds j.
  revert j. induction ins as [|i ins IH]; intros j start.
  - revert j. induction ds as [|gd ds Rest]; intro j; [reflexivity|]. exact (Rest (j+1)).
  - cbn [guarded_insts app PizlonateProof.numbered flat_map fst snd]. rewrite IH.
    change (match nm_find (CheckRenew.site_key (b_label b) start) sites,i with
      | Some g, Let q A (Check lo hi r al) [p] => Let q A (RenewIf lo hi r al) [p; Tmp g]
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
  - specialize (Before left x right Ins). change (PizlonateProof.pos pre) with (pos pre).
    rewrite Sz. destruct (edit_shape sites (b_label b) (pos left) x) as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)];
      [exact Before|reflexivity].
  - reflexivity.
Qed.

(** ## Evidence sources *)

(** A renewal can depend on another check elsewhere in the function.
    The validator indexes these checks by proof name and records getter
    positions and the future accesses that justify scheduled checks. *)

Local Definition occurs f i := exists b, In b (fn_blocks f) /\ In i (b_insts b).
Local Definition mentioned f n := nm_mem n (all_func_names_set f) = true.

Local Lemma let_mentioned f q k o vs : occurs f (Let q k o vs) ->
  mentioned f q /\ forall v, In v vs -> known_value f v.
Proof.
  intros [b [B J]]. split.
  - eapply all_func_names_set_inst; [exact B|exact J|left; now left].
  - intros [n| |] K; try exact I. eapply all_func_names_set_inst;
      [exact B|exact J|right; apply CheckReuseProof.temps_operand; exact K].
Qed.

Local Lemma observe_block {X} f b sites gs (old new : inst -> list X) :
  In b (fn_blocks f) ->
  (forall i t, occurs f i -> unchanged_shape i t -> new t = old i) ->
  (forall gd, In gd gs -> new (guard_inst gd) = []) ->
  flat_map new (b_insts (rewritten_block sites gs b)) = flat_map old (b_insts b).
Proof.
  intros B Sh Extra. unfold rewritten_block. cbn [b_insts]. rewrite flat_map_app,flat_after_map.
  assert (N : forall ds, incl ds gs -> flat_map (fun x => new (guard_inst x)) ds = []).
  { induction ds as [|d ds IH]; intros Sub; [reflexivity|]. cbn [flat_map]. rewrite Extra by (apply Sub; now left).
    apply IH. intros x J. apply Sub; now right. }
  rewrite N,app_nil_r by (intros x H; now apply filter_In in H as [H _]).
  pose proof (guarded_shape sites (b_label b) 0 (b_insts b)) as R.
  assert (Src : forall i, In i (b_insts b) -> occurs f i) by (intros; exists b; auto).
  clear B. induction R as [|i t xs ys H R IH]; [reflexivity|]. cbn [flat_map].
  rewrite (Sh _ _ (Src _ (or_introl eq_refl)) H),IH; [reflexivity|intros; apply Src; now right].
Qed.

Local Lemma observe_function {X} f sites gs (old new : inst -> list X) :
  (forall i t, occurs f i -> unchanged_shape i t -> new t = old i) ->
  (forall gd, In gd gs -> new (guard_inst gd) = []) ->
  flat_map (fun b => flat_map new (b_insts b)) (fn_blocks (edited f sites gs)) =
  flat_map (fun b => flat_map old (b_insts b)) (fn_blocks f).
Proof.
  intros Sh Ex. unfold edited,with_blocks. cbn [fn_blocks]. rewrite flat_after_map. apply flat_map_ext_in.
  intros b B. eapply observe_block; eauto.
Qed.

Local Definition pointer_row once i :=
  match i with Let q A o args =>
    match proof_pointer o args with Some p => if once_has once q then [(q,p)] else [] | None => [] end
  | _ => [] end.

Local Lemma pointer_operand o args p : proof_pointer o args = Some p -> In p args.
Proof.
  destruct o; try discriminate; destruct args as [|va [|vb [|vc [|vd xs]]]]; try discriminate;
    intros E; injection E as <-; cbn [In]; auto.
Qed.

Local Lemma ptrs_known f n p :
  lookup n (proof_pointers f (single_definitions f)) = Some p -> known_value f p.
Proof.
  intros F. apply PizlonateProof.lookup_member,in_flat_map in F as [b [B J]].
  apply in_flat_map in J as [i [K J]]. destruct i as [q cls o vs| | | | | | | | | |]; try contradiction.
  destruct cls; try contradiction. destruct (proof_pointer o vs) as [v|] eqn:P0; [|contradiction].
  destruct (once_has _ q); [|contradiction]. destruct J as [E|[]]. injection E as _ <-.
  exact (proj2 (let_mentioned _ _ _ _ _ (ex_intro _ _ (conj B K))) v (pointer_operand _ _ _ P0)).
Qed.

Local Definition renew_row once i := match renew_source once i with Some r => [r] | None => [] end.

Section Sources.
Variables (md : module) (f : func) (sites : nmap name) (gs : list guard_desc) (doms : nmap (Z*Z)).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites gs.
Let out := edited f sites gs.
Let once := single_definitions f.
Let later := single_definitions out.

Local Lemma old_has n : mentioned f n -> once_has later n = once_has once n.
Proof. exact (lookup_known _ _ _ _ Nd Plan n). Qed.

Local Lemma pointers_same : proof_pointers out later = proof_pointers f once.
Proof.
  unfold proof_pointers. apply (observe_function f sites gs (pointer_row once) (pointer_row later));
    [|reflexivity]. intros i t Occ [<-|(q & lo & hi & r & al & p & gn & -> & ->)].
  - destruct i as [q k o vs| | | | | | | | | |]; try reflexivity.
    destruct k; try reflexivity. unfold pointer_row. destruct (proof_pointer o vs); [|reflexivity].
    now rewrite old_has by (apply (proj1 (let_mentioned _ _ _ _ _ Occ))).
  - unfold pointer_row. cbn [proof_pointer]. now rewrite old_has by (apply (proj1 (let_mentioned _ _ _ _ _ Occ))).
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
    destruct (let_mentioned _ _ _ _ _ Occ) as [K V].
    rewrite (old_has q K),(old_has p (V _ (renew_operand _ _ _ _ _ _ R))). reflexivity.
  - destruct p as [n| |]; try reflexivity. cbn [renew_row renew_source].
    destruct (let_mentioned _ _ _ _ _ Occ) as [K V].
    unfold renew_row,renew_source. now rewrite (old_has q K),(old_has n (V _ (or_introl eq_refl))).
Qed.

Local Lemma getters_same : repeated_getters (guard_checks_module md) out doms later =
                            repeated_getters md f doms once.
Proof.
  rewrite !CheckReuseProof.getters_form.
  assert (Sites : CheckReuseProof.getter_sites (guard_checks_module md) out = CheckReuseProof.getter_sites md f).
  { unfold CheckReuseProof.getter_sites,out,edited,with_blocks; cbn [fn_blocks]. rewrite flat_after_map.
    apply flat_map_ext_in. intros b _. unfold rewritten_block. cbn [b_insts b_label].
    assert (Scan : forall ins ds j start,
      CheckReuseProof.getters_at (guard_checks_module md) (b_label b) j
        (guarded_insts sites (b_label b) start ins ++ map guard_inst ds) =
      CheckReuseProof.getters_at md (b_label b) j ins).
    { induction ins as [|i ins IH]; intros ds j start.
      - revert j. induction ds as [|gd ds Rest]; intro j; [reflexivity|exact (Rest (j+1))].
      - change (guarded_insts sites (b_label b) start (i::ins)) with
          (edit_inst sites (b_label b) start i :: guarded_insts sites (b_label b) (start+1) ins).
        cbn [app CheckReuseProof.getters_at]. rewrite IH.
        destruct (edit_shape sites (b_label b) start i) as [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; [|reflexivity].
        assert (Same : CheckReuseProof.getter (guard_checks_module md) i = CheckReuseProof.getter md i).
        { destruct i as [d k o args| | | | | | | | | |]; try reflexivity.
          destruct k; try reflexivity. destruct o; try reflexivity.
          destruct args as [|[| |g] [|]]; try reflexivity. unfold CheckReuseProof.getter. now rewrite local_global_same. }
        now rewrite Same. }
    apply Scan. }
  rewrite Sites. apply flat_map_ext_in. intros [[[l j] n] g] J. unfold CheckReuseProof.getter_filter.
  apply CheckReuseProof.getter_origin in J as [b [B J]]. rewrite old_has; [reflexivity|].
  exact (proj1 (let_mentioned _ _ _ _ _ (ex_intro _ _ (conj B J)))).
Qed.

Local Definition good_needs (fs : facts) := forall e, In e fs -> mentioned f (fst e).

Local Lemma put_good {T} (P0 : name*T -> Prop) n v xs :
  P0 (n,v) -> (forall e, In e xs -> P0 e) -> forall e, In e (put n v xs) -> P0 e.
Proof. intros V All e [<-|J]; auto. apply All. now apply filter_In in J as [J _]. Qed.

Local Lemma good_del n fs : good_needs fs -> good_needs (del n fs).
Proof. intros H e J. apply H. now apply filter_In in J as [J _]. Qed.

Local Lemma raise_same off sz fs e : known_value f (fst e) -> good_needs fs ->
  raise_need later off sz fs e = raise_need once off sz fs e /\ good_needs (raise_need once off sz fs e).
Proof.
  intros K G. assert (E : exact_base later e = exact_base once e) by (apply (exact_same _ _ _ _ Nd Plan); exact K). unfold raise_need. rewrite E. split; [reflexivity|].
  destruct e as [[n| |] [lo hi]]; cbn [exact_base] in *; try exact G.
  destruct ((lo =? hi) && once_has once n); [|exact G].
  destruct (near_offset lo && near_offset (lo+off+sz)); [|exact G].
  assert (Put : good_needs (put n (lo+off+sz) fs)) by (unfold good_needs; eapply (put_good (fun e => mentioned f (fst e))); assumption).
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
  pose proof (ptrs_known _ _ _ Found) as K.
  assert (All : forall e, In e (guard_chain once p) -> known_value f (fst e))
    by (intros; eapply chain_known; eassumption).
  clear Chain. clearbody fs1. revert fs1 G1. induction (guard_chain once p) as [|e es IH]; intros fs1 G1; [auto|].
  cbn [fold_left]. destruct (raise_same off (fst (access_size_align ty)) fs1 e (All _ (or_introl eq_refl)) G1) as [-> Good].
  apply IH; auto. intros e' InE. apply All. now right.
Qed.

Local Lemma accept_same i t fs : occurs f i -> unchanged_shape i t ->
  ahead_accepts later fs t = ahead_accepts once fs i.
Proof.
  intros Occ [<-|(? & ? & ? & ? & ? & ? & ? & -> & ->)]; [|reflexivity].
  destruct i as [q cls o vs| | | | | | | | | |]; try (cbn [ahead_accepts]; same_term).
  destruct cls; try (cbn [ahead_accepts]; same_term). destruct o; try (cbn [ahead_accepts]; same_term). destruct vs as [|p [|]]; try (cbn [ahead_accepts]; same_term).
  destruct (let_mentioned _ _ _ _ _ Occ) as [Q V]. unfold ahead_accepts.
  assert (Chain : guard_chain later p = guard_chain once p) by apply (chain_same _ _ _ _ Nd Plan).
  rewrite (old_has _ Q),Chain.
  match goal with |- context [existsb ?a ?xs] =>
    match goal with |- _ = ?rhs => match rhs with context [existsb ?b xs] =>
      enough (E : existsb a xs = existsb b xs) by now rewrite E end end end.
  apply eq_true_iff_eq. rewrite !existsb_exists. split; intros [e [J H]]; exists e; split; auto;
    assert (E : exact_base later e = exact_base once e) by
      (apply (exact_same _ _ _ _ Nd Plan); eapply chain_known; [exact (V p (or_introl eq_refl))|exact J]);
    cbv beta in H |- *; rewrite E in *; assumption.
Qed.

Local Lemma accepts_empty ds i : ahead_accepts ds [] i = None.
Proof.
  destruct i as [q cls o vs| | | | | | | | | |]; try reflexivity.
  destruct cls; try reflexivity. destruct o; try reflexivity. destruct vs as [|p [|]]; try reflexivity.
  unfold ahead_accepts. match goal with |- context [existsb ?fn ?xs] => enough (E : existsb fn xs = false)
    by (rewrite E,andb_false_r; reflexivity) end.
  apply not_true_is_false. rewrite existsb_exists. intros [e [_ H]].
  destruct (exact_base ds e) as [[n k]|]; [now rewrite andb_false_r in H|discriminate].
Qed.

Local Lemma back_guard gd fs : In gd gs -> good_needs fs ->
  ahead_step later (proof_pointers f once) (guard_inst gd) fs = fs.
Proof.
  intros J G. assert (L : lookup (gd_name gd) fs = None).
  { destruct (lookup _ _) as [v|] eqn:E; auto. exfalso.
    apply PizlonateProof.lookup_member in E. specialize (G _ E).
    unfold mentioned in G. cbn [fst] in G. rewrite (fresh_in_plan _ _ _ _ Plan _ J) in G. discriminate. }
  unfold ahead_step,guard_inst. cbn [ahead_transparent inst_temp_defs first_some fst raw_access].
  rewrite L. reflexivity.
Qed.

Let ptrs := proof_pointers f once.

Local Lemma back_suffix ds ins fs next js :
  incl ds gs -> good_needs fs ->
  exists nx, ahead_insts later ptrs (map guard_inst ds ++ ins) fs next js =
    ahead_insts later ptrs ins fs nx js.
Proof.
  revert next. induction ds as [|gd ds IH]; intros nx Sub G; [exists nx; reflexivity|].
  cbn [map app ahead_insts ahead_accepts guard_inst]. fold (guard_inst gd).
  pose proof (back_guard gd fs (Sub _ (or_introl eq_refl)) G) as E. fold ptrs in E. rewrite E.
  apply IH; [intros x J; apply Sub; now right|assumption].
Qed.

Local Lemma back_list xs ys : Forall2 unchanged_shape xs ys ->
  (forall i, In i xs -> occurs f i) -> forall fs nx ny js ks,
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
  destruct Next as [Next|Next]; rewrite Next; [destruct (ahead_accepts once ny i)|rewrite accepts_empty; destruct (ahead_accepts once ny i)];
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
    destruct (back_suffix (rev (guard_blocks_for gs (b_label b))) (rev (guarded_insts sites (b_label b) 0 (b_insts b))) fs [] ks) as [ny E].
    - intros gd J. apply in_rev in J. now apply filter_In in J as [J _].
    - exact G.
    - rewrite E. pose proof (HalfCheckProof.Forall2_rev _ _ _ (guarded_shape sites (b_label b) 0 (b_insts b))) as R.
      pose proof (back_list _ _ R ltac:(intros i J; exists b; split; [apply Bs; now left|now apply in_rev]) fs [] ny js ks G (or_intror eq_refl) Sub) as Both.
      destruct (ahead_insts once _ _ _ _ _) as [entry as0].
      destruct (ahead_insts later ptrs (rev (guarded_insts sites (b_label b) 0 (b_insts b))) fs ny ks) as [entry' as1]. cbn [fst snd] in Both.
      destruct Both as [<- [Good Inc]]. apply IH; [intros x J; apply Bs; now right| |exact Inc].
      unfold good_entries. eapply (put_good (fun e => good_needs (snd e))); [|exact Entries].
      cbn [snd]. unfold phis_end_needs. eapply fold_keeps; [|exact Good].
      intros ph acc _ H. destruct ph. now apply good_del. }
  apply Go; [intros b J; now apply in_rev|intros e []|apply incl_refl].
Qed.
End Sources.


Local Transparent guard_covers.

Local Lemma site_covered f sites gs doms b pre q lo hi r al p post gn :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  In b (fn_blocks f) -> b_insts b = pre ++ Let q A (Check lo hi r al) [p] :: post ->
  nm_find (CheckRenew.site_key (b_label b) (pos pre)) sites = Some gn ->
  guard_covers (single_definitions (edited f sites gs)) p (Tmp gn) lo hi = true.
Proof.
  intros Nd Plan B Ins Site. destruct (proj2 (proj2 Plan) _ _ _ Site)
    as (c & gd & Lab & Idx & J & <- & [Base [_ [Lower Upper]]] & Src & _).
  destruct Src as (blk & left & dst & size & rw & aln & v & right & lp & olo & ohi &
    Blk & Is & Label & Pos & _ & _ & _ & _ & _ & _ & Find & L & U & _).
  assert (blk = b) by (apply (same_label b_label (fn_blocks f)); auto;
    [now apply PizlonateProof.nodup_names|congruence]).
  subst blk. assert (E : Let dst A (Check 0 size rw aln) [v] = Let q A (Check lo hi r al) [p]).
  { eapply (prefix_index left pre _ _ right post); [congruence|unfold pos in *; lia]. }
  injection E as -> <- -> -> -> ->. apply guard_base_spec in Find as [Has [_ Chain]].
  assert (K : mentioned f (gc_base c)).
  { apply HalfCheckProof.first_some_spec in Chain as [[v ofs] [InC Eff]].
    cbn [fst snd] in Eff. destruct (value_eqb v (Tmp (gc_base c))) eqn:Eq; [|discriminate].
    destruct v; try discriminate. apply term_eqb_eq in Eq. subst.
    eapply (chain_known f p (Tmp (gc_base c),ofs)); [|exact InC].
    assert (Occ : occurs f (Let q A (Check 0 hi r al) [p])) by
      (exists b; split; [exact B|rewrite Ins; apply in_or_app; right; now left]).
    apply (proj2 (let_mentioned _ _ _ _ _ Occ)). now left. }
  unfold guard_covers. rewrite (proj2 (original_lookup_new _ _ _ _ Nd Plan _ J)).
  unfold guard_inst. rewrite term_eqb_refl,Base,(lookup_known _ _ _ _ Nd Plan _ K),Has.
  rewrite (chain_same _ _ _ _ Nd Plan),Chain. cbn [andb]. apply andb_true_iff. split; apply Z.leb_le; lia.
Qed.

Local Opaque guard_covers.

Local Lemma limit_names_same f sites gs :
  CheckReuseProof.limit_names (edited f sites gs) = CheckReuseProof.limit_names f.
Proof. apply block_flat_map; [on_shape|reflexivity]. Qed.

Local Lemma good_limit_reads md f sites gs doms : plan_for f doms sites gs ->
  temp_classes_ok (temp_defs f) = true -> CheckReuseProof.body_types md f ->
  limit_reads f = true -> limit_reads (edited f sites gs) = true.
Proof.
  intros Plan TC V. unfold limit_reads. fold (CheckReuseProof.limit_names (edited f sites gs))
    (CheckReuseProof.limit_names f). rewrite limit_names_same.
  destruct (CheckReuseProof.limit_names f) as [|x xs] eqn:Names; [auto|].
  assert (NoGuard : forall gd, In gd gs -> Validate.mem (gd_name gd) (x::xs) = false).
  { intros gd J. apply not_true_is_false. rewrite mem_in,<- Names. intro H.
    pose proof (CheckReuseProof.limit_class md f _ V H) as D. apply (in_map fst) in D.
    rewrite <- CheckReuseProof.definition_keys in D. apply in_map_iff in D as [[n d] [E D]].
    cbn [fst] in E. subst n. pose proof (all_defs_names _ _ _ D).
    pose proof (fresh_in_plan _ _ _ _ Plan _ J). congruence. }
  assert (NoBase : forall gd, In gd gs -> Validate.mem (gd_base gd) (x::xs) = false).
  { intros gd J. destruct (proj1 (proj2 Plan) _ J) as [_ [_ [c [Eq [Src _]]]]].
    rewrite Eq. apply not_true_is_false. rewrite mem_in,<- Names. intro H.
    pose proof (CheckReuseProof.limit_class md f _ V H) as L0.
    pose proof (valid_base _ _ _ _ V Src) as T. unfold valid_use in T.
    destruct (lookup _ _) as [k|] eqn:F; [|discriminate]. destruct k; try discriminate.
    apply PizlonateProof.lookup_member in F. apply PizlonateProof.classes_agree in TC.
    discriminate (TC _ _ _ F L0). }
  rewrite !forallb_forall. intros All t J. apply in_map_iff in J as [b [<- B]].
  specialize (All b B). repeat rewrite andb_true_iff in All |- *. destruct All as [[H Jump] Ph].
  repeat split; try assumption. apply forallb_forall. intros i I0.
  apply in_split in I0 as [pre [post E]]. destruct (output_at _ _ _ _ _ _ E)
    as [(left & inst0 & right & Ins & Sz & ->)|(gd & J & -> & _)].
  - pose proof (proj1 (forallb_forall _ _) H inst0 ltac:(rewrite Ins; apply in_or_app; right; now left)) as Old.
    destruct (edit_cases sites (b_label b) (pos left) inst0) as [Eq|(q & lo & hi & rw & al & arg & gn & Eq & Hit & New)].
    + now rewrite Eq.
    + subst inst0. rewrite New. destruct (proj2 (proj2 Plan) _ _ _ Hit) as (c & gd & _ & _ & G & <- & _).
      destruct arg; cbn [inst_uses value_temps flat_map app existsb] in Old |- *;
        rewrite (NoGuard _ G); rewrite ?orb_false_r in Old |- *; assumption || reflexivity.
  - apply filter_In in J as [J _]. cbn [guard_inst inst_uses value_temps flat_map app existsb]. now rewrite (NoBase gd J).
Qed.


(** ## Live evidence *)

(** The forward pass propagates facts about proof names and pointers.
    Every fact that survives an original instruction mentions only names
    from the input. A fresh guard therefore leaves those facts intact. *)

Local Definition good_fact f fa := mentioned f (f_q fa) /\ known_value f (f_p fa).
Local Definition good_live f (fs : list fact) := forall fa, In fa fs -> good_fact f fa.

Local Lemma good_after f i fs : good_live f fs -> good_live f (evidence_after i fs).
Proof. intros G fa J. apply G. eapply evidence_after_incl; exact J. Qed.

Local Lemma good_kill f n fs : good_live f fs -> good_live f (kill n fs).
Proof. intros G fa J. apply G. eapply kill_incl; exact J. Qed.

Local Lemma good_cons f fa fs : good_fact f fa -> good_live f fs -> good_live f (fa::fs).
Proof. intros K G a [<-|J]; auto. Qed.

Local Definition valid_edit f s i t :=
  occurs f i /\ (i = t \/ exists q lo hi r al p g,
    i = Let q A (Check lo hi r al) [p] /\ t = Let q A (RenewIf lo hi r al) [p;Tmp g] /\
    guard_covers (s_once s) p (Tmp g) lo hi = true).

Local Lemma scan_edits f sites gs doms b s :
  s_once s = single_definitions (edited f sites gs) ->
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  In b (fn_blocks f) ->
  Forall2 (valid_edit f s) (b_insts b) (guarded_insts sites (b_label b) 0 (b_insts b)).
Proof.
  intros Once Nd Plan B.
  assert (Scan : forall xs pre, b_insts b = pre ++ xs ->
    Forall2 (valid_edit f s) xs (guarded_insts sites (b_label b) (pos pre) xs)).
  { induction xs as [|i xs IH]; intros pre E; [constructor|].
    change (guarded_insts sites (b_label b) (pos pre) (i::xs)) with
      (edit_inst sites (b_label b) (pos pre) i :: guarded_insts sites (b_label b) (pos pre+1) xs).
    constructor.
    - split; [exists b; split; [exact B|rewrite E; apply in_or_app; right; now left]|].
      destruct (edit_cases sites (b_label b) (pos pre) i) as [Eq|(q & lo & hi & r & al & p & gn & -> & Hit & Eq)].
      + left. symmetry. exact Eq.
      + right. exists q,lo,hi,r,al,p,gn. repeat split; auto. rewrite Once.
        eapply site_covered; eassumption.
    - replace (pos pre+1) with (pos (pre++[i])) by (unfold pos; rewrite length_app; cbn [length]; lia).
      apply IH. now rewrite <- app_assoc. }
  exact (Scan (b_insts b) [] eq_refl).
Qed.

Local Lemma ordinary_edit f s i t : valid_edit f s i t -> CheckReuseProof.form i = CheckReuseProof.Ordinary -> t = i.
Proof. intros [_ [<-|(? & ? & ? & ? & ? & ? & ? & -> & _)]]; [reflexivity|discriminate]. Qed.

Local Lemma bounds_known f i fa how : occurs f i -> CheckReuseProof.form i = CheckReuseProof.Bounds fa how ->
  good_fact f fa /\ match how with CheckReuseProof.GuardedBy g => known_value f g | _ => True end.
Proof.
  intro Occ. destruct i as [q k o vs| | | | | | | | | |]; try discriminate.
  pose proof (let_mentioned _ _ _ _ _ Occ) as [Q Args].
  destruct k; try discriminate. all: destruct o; try discriminate.
  all: destruct vs as [|v1 [|v2 [|v3 [|v4 vs]]]]; try discriminate;
    intro E; injection E as <- <-; unfold good_fact; cbn [f_q f_p]; repeat split; auto;
    apply Args; cbn [In]; auto.
Qed.

Section EvidenceTransfer.
Variables (f : func) (sites : nmap name) (gs : list guard_desc) (doms : nmap (Z*Z)) (s0 s1 : src).
Hypothesis Nd : no_dups (map b_label (fn_blocks f)) = true.
Hypothesis Plan : plan_for f doms sites gs.
Hypothesis Old : s_once s0 = single_definitions f.
Hypothesis New : s_once s1 = single_definitions (edited f sites gs).
Hypothesis Ren : s_renews s1 = s_renews s0.
Hypothesis Get : s_getters s1 = s_getters s0.
Hypothesis Ahead : incl (s_ahead s0) (s_ahead s1).

Local Lemma allowed_same i : occurs f i -> CheckReuseProof.allowed s1 (CheckReuseProof.form i) =
                                           CheckReuseProof.allowed s0 (CheckReuseProof.form i).
Proof.
  intro Occ. destruct (CheckReuseProof.form i) as [| |fa how| |] eqn:F; try (cbn [CheckReuseProof.allowed]; same_term).
  destruct (bounds_known _ _ _ _ Occ F) as [[Q P0] K].
  destruct how as [|v|bd v|vl vh|v|v]; unfold CheckReuseProof.allowed,CheckReuseProof.justified; rewrite ?Ren,?Old,?New;
    try same_term.
  all: try (destruct v as [n| |]; try same_term; destruct (lookup n (s_renews s0)) as [[[[base lo] hi] al]|];
    try same_term; rewrite (distance_same _ _ _ _ Nd Plan _ _ P0); reflexivity).
  all: first [apply (renewable_same _ _ _ _ Nd Plan); exact P0
    |apply (guard_same _ _ _ _ Nd Plan); exact K|apply (limit_same _ _ _ _ Nd Plan)].
Qed.

Local Lemma generic_forward i a b fs rest live :
  pass_special i = false -> good_live f fs -> checked_inst_rest s0 i a fs = Some (rest,live) ->
  rest = a /\ good_live f live /\ checked_inst_rest s1 i b fs = Some (b,live).
Proof.
  intros N G. rewrite !checked_inst_rest_generic by exact N. intro E.
  destruct (generic_rest_shape _ _ _ _ _ _ E) as [-> [Shape _]].
  split; [reflexivity|]. split.
  - destruct Shape as [->|(d & _ & _ & ->)]; auto using good_after,good_kill.
  - unfold generic_rest in E |- *. rewrite Get,New. rewrite Old in E.
    destruct (raw_access i) as [[[[q ty] off] r]|].
    + destruct (fact_of q fs) as [fa|]; [rewrite (covered_same _ _ _ _ Nd Plan) by (intros; now apply G)|].
      all: match type of E with (if ?ok then _ else _) = _ => destruct ok end; congruence.
    + match type of E with (if ?ok then _ else _) = _ => destruct ok end; congruence.
Qed.

Local Lemma good_added i acc fs : occurs f i -> good_live f fs ->
  good_live f (CheckReuseProof.added (CheckReuseProof.form i) acc fs).
Proof.
  intros Occ G. destruct (CheckReuseProof.form i) as [| |fa how| |] eqn:K; try (intros x []; fail).
  - apply good_after,good_cons; [exact (proj1 (bounds_known _ _ _ _ Occ K))|now apply good_kill].
  - apply good_after. now apply good_kill.
Qed.

Local Lemma scheduled_args md ds i : valid_inst md ds i = true -> CheckReuseProof.form i = CheckReuseProof.Scheduled ->
  exists q lo hi r al ahi p, i = Let q A (CheckAhead lo hi r al ahi) [p].
Proof.
  intros T. destruct i as [q k o vs| | | | | | | | | |]; try discriminate.
  destruct k; try discriminate. all: destruct o; try discriminate;
    destruct vs as [|v1 [|v2 [|v3 [|v4 vs]]]]; try discriminate;
    intro E; try solve [do 7 eexists; reflexivity];
    cbn [valid_inst op_arg_classes length Nat.eqb] in T; repeat rewrite andb_true_iff in T; tauto || intuition discriminate.
Qed.


Variable md : module.
Hypothesis Ty : CheckReuseProof.body_types md f.

Local Lemma forward_step i t xs ys extras fs rest live :
  valid_edit f s1 i t -> Forall2 (valid_edit f s1) xs ys -> good_live f fs ->
  checked_inst_rest s0 i xs fs = Some (rest,live) ->
  exists zs, (length zs <= length ys)%nat /\ Forall2 (valid_edit f s1) rest zs /\ good_live f live /\
    checked_inst_rest s1 t (ys++extras) fs = Some (zs++extras,live).
Proof.
  intros [Occ Edit] R G Step. destruct Edit as [<-|(q & lo & hi & r & al & p & gn & -> & -> & Cover)].
  - destruct (CheckReuseProof.form_split i) as [O|[Sched|[N A0]]].
    + destruct (generic_forward i xs (ys++extras) fs rest live (CheckReuseProof.ordinary_generic _ O) G Step)
        as [-> [Good Eq]]. exists ys. auto.
    + destruct Occ as [b [B I0]]. destruct (scheduled_args _ _ i (Ty _ _ B I0) Sched)
        as (q & lo & hi & r & al & ahi & p & ->).
      cbn [checked_inst_rest] in Step |- *. destruct (Validate.mem q (s_ahead s0)) eqn:M; [|discriminate].
      apply mem_in in M. assert (M' : Validate.mem q (s_ahead s1) = true) by (apply mem_in,Ahead,M).
      rewrite M'. cbn [negb] in Step |- *. inversion R as [|acc t xs' ys' EditAcc Tail]; subst; [discriminate|].
      destruct (proof_use acc q lo ahi r al && ahead_transparent acc) eqn:Follow; [|discriminate].
      pose proof (proj1 (andb_true_iff _ _) Follow) as [Use _].
      assert (Fm : CheckReuseProof.form acc = CheckReuseProof.Ordinary).
      { apply (CheckReuseProof.following_form (CheckReuseProof.Bounds (mkFact q p lo ahi r al) CheckReuseProof.Immediate)). exact Use. }
      rewrite (ordinary_edit _ _ _ _ EditAcc Fm). injection Step as <- <-. exists ys'. split; [cbn [length]; lia|]. split; [exact Tail|].
      split; [|cbn [app]; now rewrite Follow]. unfold after_check. apply good_after,good_cons; [|now apply good_after].
      destruct (let_mentioned _ _ _ _ _ (ex_intro _ _ (conj B I0))) as [Q Args].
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
    split; [|cbn [app]; rewrite Use; reflexivity]. unfold after_check. apply good_after,good_cons; [|now apply good_after].
    destruct (let_mentioned _ _ _ _ _ Occ) as [Q Args]. split; [exact Q|apply Args; now left].
Qed.

Local Lemma fresh_kill gd fs : In gd gs -> good_live f fs -> kill (gd_name gd) fs = fs.
Proof.
  intros J G. unfold kill. apply forallb_filter_id,forallb_forall. intros fa H.
  destruct (G _ H) as [Q P0]. pose proof (fresh_in_plan _ _ _ _ Plan _ J) as Fresh.
  apply negb_true_iff,orb_false_iff. split.
  - apply name_eqb_false. intro E. unfold mentioned in Q. congruence.
  - destruct (f_p fa) as [n| |]; try reflexivity. apply name_eqb_false. intro E. subst n.
    change (mentioned f (gd_name gd)) in P0. unfold mentioned in P0. congruence.
Qed.

Local Lemma guard_suffix_checks ds fs : incl ds gs -> good_live f fs -> forall fuel,
  (length ds <= fuel)%nat -> checked_insts s1 fuel (map guard_inst ds) fs = Some fs.
Proof.
  intros Sub G. induction ds as [|gd ds IH]; intros [|fuel] Len; cbn [length] in Len; try lia; try reflexivity.
  cbn [map checked_insts checked_inst_rest guard_inst raw_access evidence_after evidence_preserving inst_def_first fst snd].
  change (checked_insts s1 fuel (map guard_inst ds) (kill (gd_name gd) fs) = Some fs). rewrite (fresh_kill _ _ (Sub _ (or_introl eq_refl)) G). apply IH; [intros x J; apply Sub; now right|lia].
Qed.

Local Lemma forward_list fuel xs ys ds fs live : Forall2 (valid_edit f s1) xs ys ->
  incl ds gs -> good_live f fs -> checked_insts s0 fuel xs fs = Some live ->
  good_live f live /\ forall budget, (length ys + length ds <= budget)%nat ->
    checked_insts s1 budget (ys++map guard_inst ds) fs = Some live.
Proof.
  revert xs ys fs. induction fuel as [|fuel IH]; intros xs ys fs R Sub G Run;
    destruct R as [|i t xs ys Edit Tail]; try discriminate;
    try solve [injection Run as <-; split; [exact G|intros budget Len; now apply guard_suffix_checks]].
  cbn [checked_insts] in Run. destruct (checked_inst_rest s0 i xs fs) as [[rest row]|] eqn:Step; [|discriminate].
  destruct (forward_step i t xs ys (map guard_inst ds) fs rest row Edit Tail G Step) as [zs [Size [R [Good Out]]]].
  destruct (IH _ _ _ R Sub Good Run) as [Done More]. split; [exact Done|].
  intros [|budget] Len; cbn [length] in Len; [lia|]. cbn [app checked_insts]. rewrite Out. apply More.
  lia.
Qed.
End EvidenceTransfer.


Local Lemma entry_same f sites gs exits b :
  entry_live (edited f sites gs) exits (rewritten_block sites gs b) = entry_live f exits b.
Proof. unfold entry_live,incoming. change (fn_blocks (edited f sites gs)) with
  (map (rewritten_block sites gs) (fn_blocks f)). now rewrite flat_after_map.
Qed.

Local Lemma entry_good f exits b :
  (forall e, In e exits -> good_live f (snd e)) -> good_live f (entry_live f exits b).
Proof.
  intros G. unfold entry_live,entry_kill. eapply fold_keeps.
  - intros [n k args] fs _ Good. exact (good_kill f n _ Good).
  - assert (Edge : forall e, good_live f (edge_set exits e)).
    { intros [l poll]. unfold edge_set. cbn [fst snd]. destruct poll; [intros fa []|].
      destruct (lookup l exits) as [fs|] eqn:E; [|intros fa []]. apply PizlonateProof.lookup_member in E. exact (G _ E). }
    destruct (incoming _ _) as [|e es]; [intros fa []|]. intros fa J.
    apply filter_In in J as [J _]. exact (Edge _ _ J).
Qed.

Local Lemma evidence_valid md f sites gs doms : no_dups (map b_label (fn_blocks f)) = true ->
  plan_for f doms sites gs -> setjmp_func f = false -> CheckReuseProof.body_types md f ->
  let out := edited f sites gs in evidence_pass (stage_sources md f doms) f = true ->
  evidence_pass (stage_sources (guard_checks_module md) out doms) out = true.
Proof.
  intros Nd Plan Sj Ty out. set (s0 := stage_sources md f doms).
  set (s1 := stage_sources (guard_checks_module md) out doms).
  assert (Facts : s_once s0 = single_definitions f /\ s_once s1 = single_definitions out /\
    s_renews s1 = s_renews s0 /\ s_getters s1 = s_getters s0 /\ incl (s_ahead s0) (s_ahead s1)).
  { unfold s0,s1,stage_sources,out. rewrite edited_setjmp,Sj. cbn [s_once s_renews s_getters s_ahead].
    repeat split; [apply (renews_same _ _ _ _ Nd Plan)|apply (getters_same _ _ _ _ _ Nd Plan)|apply (ahead_more _ _ _ _ Nd Plan)]. }
  destruct Facts as (Old & New & Ren & Get & Ahead).
  rewrite !evidence_pass_exits. destruct (pass_exits s0 f) as [result|] eqn:Input; [|discriminate].
  intros _. enough (Output : pass_exits s1 out = Some result) by now rewrite Output.
  unfold pass_exits in Input |- *. change (fn_blocks out) with (map (rewritten_block sites gs) (fn_blocks f)).
  assert (Go : forall bs, incl bs (fn_blocks f) -> forall exits,
    (forall e, In e exits -> good_live f (snd e)) ->
    fold_left (pass_block s0 f) bs (Some exits) = Some result ->
    fold_left (pass_block s1 out) (map (rewritten_block sites gs) bs) (Some exits) = Some result).
  { induction bs as [|b bs IH]; intros Sub exits G Run; [exact Run|].
    cbn [map fold_left] in Run |- *. rewrite pass_block_some in Run. rewrite pass_block_some.
    destruct (checked_insts s0 _ _ _) as [live|] eqn:Walk; [|now rewrite pass_fold_none in Run].
    assert (B : In b (fn_blocks f)) by (apply Sub; now left).
    pose proof (scan_edits _ _ _ _ _ _ New Nd Plan B) as Rows.
    set (ds := guard_blocks_for gs (b_label b)).
    assert (D : incl ds gs) by (intros gd J; now apply filter_In in J as [J _]).
    destruct (forward_list _ _ _ _ _ _ Nd Plan Old New Ren Get Ahead _ Ty _ _ _ ds _ _ Rows D
      (entry_good f exits b G) Walk) as [Good OK].
    unfold out at 2. rewrite entry_same. unfold rewritten_block at 2 3. cbn [b_insts]. fold ds.
    rewrite OK by (rewrite length_app,length_map; lia).
    apply IH; [intros x J; apply Sub; now right| |exact Run].
    eapply (put_good (fun e => good_live f (snd e))); assumption. }
  apply Go; [apply incl_refl|intros e []|exact Input].
Qed.


(** ## Validation of the module *)

(** Each transformed function retains its block labels, edges and signature.
    The validator can therefore reuse its original dominator intervals
    and resolve calls against the same signatures throughout the module. *)

Local Lemma empty_edit f : edited f nm_empty [] = f.
Proof.
  assert (Empty : forall l j ins, guarded_insts nm_empty l j ins = ins).
  { intros l j ins. revert j. induction ins as [|i ins IH]; intros j; [reflexivity|].
    cbn [guarded_insts]. now rewrite nm_find_empty,IH. }
  unfold edited,with_blocks. rewrite map_id_ext by
    (intros b _; unfold rewritten_block; rewrite Empty; cbn [guard_blocks_for filter map];
     rewrite app_nil_r; now destruct b). now destruct f.
Qed.

Local Lemma stage_valid md f sites gs doms :
  no_dups (map b_label (fn_blocks f)) = true -> plan_for f doms sites gs ->
  (setjmp_func f = true -> edited f sites gs = f) ->
  temp_classes_ok (temp_defs f) = true -> CheckReuseProof.body_types md f ->
  stage_func md f doms = true -> stage_func (guard_checks_module md) (edited f sites gs) doms = true.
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
  valid_func md f = true -> valid_func (guard_checks_module md) (edited f sites gs) = true.
Proof.
  intros BD Plan Skip. set (out := edited f sites gs).
  assert (Blocks : fn_blocks out = map (rewritten_block sites gs) (fn_blocks f)) by reflexivity.
  assert (Dom : block_intervals (fn_blocks out) = Some doms)
    by (rewrite Blocks; unfold block_intervals in BD |- *; now rewrite cfg_edited).
  assert (Labels : map b_label (fn_blocks out) = map b_label (fn_blocks f))
    by (rewrite Blocks,map_map; reflexivity).
  assert (Entry : forall l, existsb (fun b => Validate.mem l (succ_labels (b_jump b))) (fn_blocks out) =
    existsb (fun b => Validate.mem l (succ_labels (b_jump b))) (fn_blocks f))
    by (intro l; rewrite Blocks; apply exists_map_blocks; reflexivity).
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
      pose proof (all_defs_names _ _ _ K). pose proof (fresh_in_plan _ _ _ _ Plan gd J). congruence.
  - exact (proj1 (classes_plan _ _ _ _ Nd Plan TC)).
  - eapply definitions_still_dominate; eassumption.
  - now apply locals_still_valid.
  - exact (new_blocks_valid _ _ _ _ _ Nd Plan TC Bl).
  - apply orb_true_iff in Stage as [N|V]; apply orb_true_iff; [now left|right].
    eapply stage_valid; try eassumption. exact (CheckReuseProof.block_input_types _ _ Bl).
Qed.

Local Lemma guard_valid_func md f : valid_func md f = true ->
  valid_func (guard_checks_module md) (guard_checks_func f) = true.
Proof.
  intro V. destruct (function_plan f) as [E|(doms & sites & gs & BD & Nd & Sj & Plan & ->)].
  - rewrite E. destruct (block_intervals (fn_blocks f)) as [doms|] eqn:BD.
    + rewrite <- (empty_edit f) at 1. eapply edited_valid_func; [exact BD| |intros _; apply empty_edit|exact V].
      split; [constructor|]. split; [intros gd []|intros l j gn H; now rewrite nm_find_empty in H].
    + unfold valid_func in V. destruct (fn_blocks f); [discriminate|now rewrite BD in V].
  - eapply edited_valid_func; [exact BD|exact Plan|congruence|exact V].
Qed.

(** Every module that the validator accepts remains valid after guard insertion. *)
Theorem guard_checks_preserves_valid : forall md,
  Validate.valid md = Some true -> Validate.valid (guard_checks_module md) = Some true.
Proof.
  intros md. unfold Validate.valid.
  match goal with |- context [existsb ?p (guard_checks_module md)] =>
    assert (E : existsb p (guard_checks_module md) = existsb p md)
      by (apply exists_map_blocks; intros [f| | |] _; reflexivity); rewrite E end.
  destruct (existsb _ md); [discriminate|]. intros H. injection H as H. f_equal.
  unfold valid_items in H |- *. rewrite module_names_same. apply andb_true_iff in H as [Names V].
  apply andb_true_iff. split; [exact Names|]. rewrite forallb_forall in V |- *.
  intros t J. apply in_map_iff in J as [it [<- J]]. specialize (V _ J).
  destruct it as [f| | |]; cbn [guard_checks_item]; [now apply guard_valid_func|reflexivity|now rewrite data_same|now rewrite alias_same].
Qed.


(** ## Runtime soundness *)

(** The runtime soundness theorem rules out an [[unchecked]] outcome for
    every module that the validator accepts. The guard pass preserves
    that premise both on its own and after reuse and renewal. *)

Module CheckGuardSound (R : Runtime).

  Module PS := PizlonateSound R.

  (** A reachable configuration of a guarded valid module cannot take an unchecked step. *)
  Theorem valid_guard_checks_no_unchecked : forall md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true ->
    ge_module ge = guard_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (guard_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros md ge f xs fr m fuel s0 c s w V.
    exact (PS.valid_module_no_unchecked ge (guard_checks_module md) f xs fr m fuel s0 c s w
      (guard_checks_preserves_valid _ V)).
  Qed.

  (** Guard insertion preserves the runtime guarantee for modules produced by pizlonation. *)
  Theorem pizlonate_guard_checks_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = guard_checks_module md -> ge_free ge = R.free ->
    In (IFunc f) (guard_checks_module md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros m_in m_out md ge f xs fr m fuel s0 c s w Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as [out [Decode V]].
    rewrite Dec in Decode. injection Decode as <-.
    exact (valid_guard_checks_no_unchecked md ge f xs fr m fuel s0 c s w V).
  Qed.

  (** Plain reuse and zero-distance renewal preserve the premises needed by the final guard pass. *)
  Theorem pizlonate_guard_pipeline_no_unchecked : forall m_in m_out md ge f xs fr m fuel s0 c s w,
    let md' := guard_checks_module (CheckRenew.renew_checks_module CheckRenew.RNZero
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
    apply guard_checks_preserves_valid,CheckRenewProof.renew_checks_preserves_valid.
    - apply CheckReuseProof.reuse_checks_preserves_valid; [exact V|].
      exact (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Input Run Dec).
    - apply CheckRenewProof.unstaged_implies_no_renew_readers,CheckRenewProof.reuse_checks_preserves_unstaged.
      exact (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Dec).
  Qed.
End CheckGuardSound.

Module InterpCheckGuardSound := CheckGuardSound InterpRuntime.

(** The interpreter can execute a guarded valid module from any ready initial state. *)
Corollary interp_guard_checks_no_unchecked : forall md globals f xs fr m fuel s0 c s w,
  let md' := guard_checks_module md in
  let ge := mkGenv md' globals InterpRuntime.free in
  Validate.valid md = Some true -> In (IFunc f) md' -> call_frame f xs = Some fr ->
  InterpRuntime.ready s0 m ->
  InterpCheckGuardSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros md globals f xs fr m fuel s0 c s w md' ge V.
  exact (InterpCheckGuardSound.valid_guard_checks_no_unchecked md ge f xs fr m fuel s0 c s w V eq_refl eq_refl).
Qed.

(** The interpreter excludes unchecked outcomes after pizlonation and guard insertion. *)
Corollary interp_pizlonate_guard_checks_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := guard_checks_module md in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckGuardSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpCheckGuardSound.pizlonate_guard_checks_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** The same interpreter guarantee holds when reuse and renewal precede guard insertion. *)
Corollary interp_pizlonate_guard_pipeline_no_unchecked : forall m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := guard_checks_module (CheckRenew.renew_checks_module CheckRenew.RNZero
    (CheckReuse.reuse_checks_module CheckReuse.RPlain md)) in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckGuardSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpCheckGuardSound.pizlonate_guard_pipeline_no_unchecked m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** The example loop loads a word through the pointer computed in its body.
    Its entry guard covers that load on every iteration. *)
Example example_guard_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_guard_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_guard_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckGuardSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c, s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  destruct example_guard_checks as [Eq [_ [V _]]].
  assert (Output : md = guard_checks_module [IFunc example_guard_input]) by
    (unfold md,guard_checks_module; cbn [map guard_checks_item]; now rewrite Eq).
  apply (InterpCheckGuardSound.valid_guard_checks_no_unchecked [IFunc example_guard_input]);
    [exact V|exact Output|reflexivity|rewrite <- Output; now left].
Qed.
