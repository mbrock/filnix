(** Check renewal uses an earlier heap check to justify a later access.
    The validator must still find each earlier [[check]] at its definition
    site after the pass has rewritten the function. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Permutation Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics Machine
  Validate ValidFast Transport Walk Dominance Coverage Evidence Sites Invariant Soundness.
From Backend Require Import Order CheckReuse CheckRenew PizlonateSoundness.
From Backend Require Pizlonate PizlonateEvidenceProof PizlonateProof HalfCheck HalfCheckProof
  CheckReuseProof IrTerm.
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

(** ## Input instructions

    The refinement checker looks for plain heap checks in the input.
    Validity preservation allows scheduled checks, but requires that each
    renewal in the output come from this run of the pass. *)

(** A plain-check input excludes the scheduled form even when its operands are
    malformed. *)
Local Definition plain_op i :=
  match i with Let _ _ (CheckAhead _ _ _ _ _) _ => false | _ => true end.
(** The function test examines every instruction, including instructions in
    unreachable blocks. *)
Local Definition body_all test f :=
  forallb (fun b => forallb test (b_insts b)) (fn_blocks f).

(** Each of the three excluded operations takes a proof from another instruction. *)
Local Definition no_reader i :=
  match i with Let _ _ (Renew _ _ _ _ | RenewHull _ _ _ _ | HalfCheck _ _ _ _ _) _ => false | _ => true end.

(** The module test applies the instruction restriction to every core function. *)
Local Definition all_instructions (test : inst -> bool) (md : module) : bool :=
  forallb (fun it => match it with
    | IFunc f => body_all test f
    | _ => true end) md.

(** The refinement checker can identify every source check when the input
    contains no scheduled checks. *)
Definition no_check_ahead_module (md : module) : bool := all_instructions plain_op md.

(** A function can enter the renewal pass without any instructions that
    read an earlier check as a renewal source. *)
Definition no_renew_readers_module (md : module) : bool := all_instructions no_reader md.

(** A pointwise implication between instruction tests also holds over a whole
    module. *)
Local Lemma all_instructions_impl (p q : inst -> bool) md :
  (forall i, p i = true -> q i = true) ->
  all_instructions p md = true -> all_instructions q md = true.
Proof.
  intros Step H. apply forallb_forall. intros it Hit.
  apply (proj1 (forallb_forall _ _) H) in Hit. destruct it as [f| | |]; try reflexivity.
  apply forallb_forall. intros b Hb. apply (proj1 (forallb_forall _ _) Hit) in Hb.
  apply forallb_forall. intros i Hi. apply Step. exact (proj1 (forallb_forall _ _) Hb i Hi).
Qed.

(** Pizlonation emits no scheduled checks. *)
Lemma unstaged_implies_no_check_ahead : forall md,
  PizlonateEvidenceProof.unstaged_checks_module md = true -> no_check_ahead_module md = true.
Proof.
  intro md. apply (all_instructions_impl PizlonateEvidenceProof.unstaged_checks_inst).
  intros [q k o args| | | | | | | | | |]; try easy. destruct o; easy.
Qed.

(** Pizlonation emits no instructions that renew an earlier access proof. *)
Lemma unstaged_implies_no_renew_readers : forall md,
  PizlonateEvidenceProof.unstaged_checks_module md = true -> no_renew_readers_module md = true.
Proof.
  intro md. apply (all_instructions_impl PizlonateEvidenceProof.unstaged_checks_inst).
  intros [q k o args| | | | | | | | | |]; try easy. destruct o; easy.
Qed.

(** Reuse can redirect a raw access and remove its check. Both edits
    preserve the instruction restriction that pizlonation establishes. *)
Lemma reuse_checks_preserves_unstaged : forall mode md,
  PizlonateEvidenceProof.unstaged_checks_module md = true ->
  PizlonateEvidenceProof.unstaged_checks_module (reuse_checks_module mode md) = true.
Proof.
  intros mode md H. unfold PizlonateEvidenceProof.unstaged_checks_module in *.
  apply forallb_forall. intros it Hin. apply in_map_iff in Hin as (old & <- & Hin).
  apply (proj1 (forallb_forall _ _) H) in Hin. destruct old as [f| | |]; try reflexivity.
  destruct (CheckReuseProof.function_layout md mode f) as (_ & _ & _ & _ & Bs).
  cbn [reuse_checks_item]. unfold PizlonateEvidenceProof.unstaged_checks_func in *.
  induction Bs as [|b c bs cs (_ & _ & _ & m & once & rep & info & st & fs & Scan) _ IH];
    cbn [forallb] in *; [reflexivity|].
  apply andb_true_iff in Hin as [B T]. apply andb_true_iff. split; [|now apply IH].
  rewrite (CheckReuseProof.scan_forallb _ _ _ _ _ _ _ _ _ Scan); [exact B|].
  intros fa acc q d A0. destruct (CheckReuseProof.reusable_shapes _ _ _ A0) as
    [(dst & k & t & off & ->)|[(dst & off & es & ->)|(w & off & v & ->)]]; reflexivity.
Qed.

(** ## Visiting definitions in dominance order

    Each pass records the sites it has rewritten as it visits blocks.
    A source in another block has a smaller preorder number than its use,
    so a later visit cannot rewrite that source. *)

(** The pass obtains its intervals from the same dominator tree as the validator. *)
Local Lemma depth_intervals bs ds doms :
  dom_depths_intervals bs = Some (ds, doms) -> block_intervals bs = Some doms.
Proof.
  unfold dom_depths_intervals, block_intervals.
  destruct (func_cfg bs) as [g|]; [|discriminate].
  destruct (cfg_idoms g) as [ids|]; [|discriminate].
  destruct (dom_children g ids), (dom_intervals g ids); cbn; congruence.
Qed.

(** A strict dominator has a smaller preorder number. Equal numbers would make the
    two blocks dominate each other. *)
Local Lemma strict_preorder b0 bs doms a b pa la pb lb :
  block_intervals (b0 :: bs) = Some doms -> a <> b ->
  nm_find a doms = Some (pa, la) -> nm_find b doms = Some (pb, lb) ->
  dominates doms a b = true -> pa < pb.
Proof.
  intros D Ne A0 B0 Dom.
  assert (Re : is_reachable doms b = true) by (unfold is_reachable, nm_mem; now rewrite B0).
  pose proof (dominates_refl _ _ _ D b Re) as Self.
  assert (Asym : dominates doms b a <> true) by (intro H; apply Ne; eapply dom_antisym; eauto).
  unfold dominates, dominates_by_interval in *. rewrite A0, B0 in Dom, Asym.
  rewrite B0 in Self. destruct (Z.eq_dec pa pb) as [->|N].
  - now rewrite Self in Asym.
  - apply andb_true_iff in Dom as [Le _]. apply Z.leb_le in Le. lia.
Qed.

Section MergeOrder.
Context {X : Type} (cmp : X -> X -> Datatypes.comparison).

(** Each merge step takes a head from one input. The combined input length gives
    the merge enough steps to retain every element. *)
Local Lemma merge_elements : forall n (xs ys : list X),
  (length xs + length ys <= n)%nat ->
  Permutation (merge_steps cmp n xs ys) (xs ++ ys).
Proof.
  induction n as [|n IH]; intros [|x xs] [|y ys] H; cbn [length] in H;
    cbn [merge_steps app]; rewrite ?app_nil_r; try reflexivity; try lia.
  destruct (cmp x y); try (apply perm_skip; apply IH; cbn [length]; lia).
  eapply Permutation_trans; [apply perm_skip; apply (IH (x :: xs) ys); cbn [length]; lia|].
  apply Permutation_middle.
Qed.

(** The merge driver supplies the combined length as its fuel. *)
Local Lemma merge_perm xs ys : Permutation (merge cmp xs ys) (xs ++ ys).
Proof. apply merge_elements. lia. Qed.

(** Each occupied stack entry contributes the elements of one sorted run. *)
Local Definition stack_contents (stack : list (option (list X))) :=
  flat_map (fun r => match r with Some xs => xs | None => [] end) stack.

(** Pushing a run preserves all its elements through the merges with occupied
    entries. *)
Local Lemma push_elements : forall stack run,
  Permutation (stack_contents (push_run cmp stack run)) (run ++ stack_contents stack).
Proof.
  induction stack as [|[r|] stack IH]; intro run; cbn [push_run stack_contents flat_map app];
    try reflexivity.
  eapply Permutation_trans; [apply IH|]. rewrite app_assoc.
  apply Permutation_app_tail. eapply Permutation_trans; [apply merge_perm|apply Permutation_app_comm].
Qed.

(** The final merge retains every element in the run stack. *)
Local Lemma runs_elements : forall stack,
  Permutation (merge_runs cmp stack) (stack_contents stack).
Proof.
  induction stack as [|[r|] stack IH]; cbn [merge_runs stack_contents flat_map app]; try assumption; try reflexivity.
  eapply Permutation_trans; [apply merge_perm|].
  eapply Permutation_trans; [apply Permutation_app_comm|now apply Permutation_app_head].
Qed.

(** Sorting preserves multiplicity as well as membership. *)
Local Lemma msort_perm xs : Permutation (msort cmp xs) xs.
Proof.
  unfold msort. eapply Permutation_trans; [apply runs_elements|].
  replace xs with (xs ++ stack_contents []) at 2 by now rewrite app_nil_r.
  generalize (@nil (option (list X))). induction xs as [|x xs IH]; intro stack; [reflexivity|].
  cbn [fold_left]. eapply Permutation_trans; [apply IH|].
  eapply Permutation_trans; [apply Permutation_app_head; apply push_elements|].
  symmetry. apply Permutation_middle.
Qed.

(** A property of empty lists and singletons holds of the sorted list when merging
    two runs preserves it. *)
Local Lemma msort_invariant (P0 : list X -> Prop) :
  P0 [] -> (forall x, P0 [x]) -> (forall xs ys, P0 xs -> P0 ys -> P0 (merge cmp xs ys)) ->
  forall xs, P0 (msort cmp xs).
Proof.
  intros E Sg M. set (ok := fun r : option (list X) => match r with Some l => P0 l | None => True end).
  assert (Push : forall stack run, Forall ok stack -> P0 run -> Forall ok (push_run cmp stack run)).
  { intros stack run H. revert run. induction H as [|[r|] stack R T IH]; intros run U;
      cbn [push_run]; constructor; cbn [ok] in *; auto. }
  assert (Runs : forall stack, Forall ok stack -> P0 (merge_runs cmp stack)).
  { intros stack H. induction H as [|[r|] stack R T IH]; cbn [ok merge_runs] in *; auto. }
  intro xs. apply Runs.
  assert (F : forall stack, Forall ok stack ->
    Forall ok (fold_left (fun st x => push_run cmp st [x]) xs stack)).
  { induction xs; intros stack H; cbn [fold_left]; auto. }
  apply F. constructor.
Qed.
End MergeOrder.

(** Blocks can share a position in the sorting relation when their keys compare
    equal. *)
Local Definition key_le (x y : Z * block) := fst x <= fst y.
(** The sorter compares the preorder numbers attached to its blocks. *)
Local Definition key_cmp (x y : Z * block) := Z.compare (fst x) (fst y).

(** A merge of sorted runs stays sorted because each step emits the smaller head. *)
Local Lemma merge_order : forall n xs ys, (length xs + length ys <= n)%nat ->
  StronglySorted key_le xs -> StronglySorted key_le ys ->
  StronglySorted key_le (merge_steps key_cmp n xs ys).
Proof.
  induction n as [|n IH]; intros [|x xs] [|y ys] L Hx Hy; cbn [length] in L;
    cbn [merge_steps]; try assumption; try lia.
  inversion Hx as [|? ? Sx Ax]; subst. inversion Hy as [|? ? Sy Ay]; subst.
  assert (Keep : forall z u v, (length u + length v <= n)%nat ->
      Forall (key_le z) u -> Forall (key_le z) v -> Forall (key_le z) (merge_steps key_cmp n u v)).
  { intros z u v H U V. rewrite Forall_forall in *. intros t T.
    apply (Permutation_in _ (merge_elements key_cmp n u v H)) in T.
    apply in_app_or in T as [T|T]; auto. }
  assert (Trans : forall x y ts, key_le x y -> Forall (key_le y) ts -> Forall (key_le x) ts).
  { intros a b ts Le H. eapply Forall_impl; [|exact H]. unfold key_le in *. intros; lia. }
  unfold key_cmp at 1. destruct (Z.compare_spec (fst x) (fst y));
    constructor; try (apply IH; cbn [length]; auto; lia).
  all: apply Keep; cbn [length]; try lia; auto; constructor; unfold key_le in *; eauto; try lia.
  all: eapply Trans; eauto; unfold key_le; lia.
Qed.

(** Sorting the keyed blocks puts every later key at or above every earlier one. *)
Local Lemma sorted_keys xs : StronglySorted key_le (msort key_cmp xs).
Proof.
  apply msort_invariant; [constructor|intros; repeat constructor|].
  intros u v U V. apply merge_order; auto.
Qed.

(** The dominator map supplies each reachable label's preorder number. Only
    reachable labels participate in the traversal. *)
Local Definition rank (doms : nmap (Z*Z)) l :=
  match nm_find l doms with Some (p,_) => p | None => 0 end.
(** A block takes its preorder number from its label. *)
Local Definition pre_number (doms : nmap (Z * Z)) b :=
  rank doms (b_label b).
(** The block traversal orders blocks by their preorder numbers. *)
Local Definition pre_le doms a b := pre_number doms a <= pre_number doms b.

(** Every block the pass visits is reachable and belongs to the function. The
    visit order respects its preorder numbers. *)
Local Lemma ordered_blocks doms bs :
  StronglySorted (pre_le doms) (preorder_blocks doms bs) /\
  (forall b, In b (preorder_blocks doms bs) -> In b bs /\ is_reachable doms (b_label b) = true).
Proof.
  unfold preorder_blocks. set (keys := flat_map _ bs).
  assert (Keys : forall p b, In (p,b) (msort key_cmp keys) ->
     In b bs /\ is_reachable doms (b_label b) = true /\ pre_number doms b = p).
  { intros p b H. apply (Permutation_in _ (msort_perm key_cmp keys)) in H.
    unfold keys in H. apply in_flat_map in H as (c & C & E).
    destruct (nm_find (b_label c) doms) as [[j last]|] eqn:F; [|contradiction].
    destruct E as [E|[]]. injection E as -> ->. unfold pre_number, rank, is_reachable, nm_mem.
    now rewrite F. }
  split.
  - change (StronglySorted (pre_le doms) (map snd (msort key_cmp keys))).
    pose proof (sorted_keys keys) as S. clearbody keys.
    induction S as [|[p b] tail S IH A0]; cbn [map]; constructor.
    + apply IH. intros j c T. apply Keys. now right.
    + apply Forall_forall. intros c C. apply in_map_iff in C as ([j d] & <- & T).
      destruct (Keys p b (or_introl eq_refl)) as (_ & _ & B).
      destruct (Keys j d (or_intror T)) as (_ & _ & D).
      apply (proj1 (Forall_forall _ _) A0) in T. unfold pre_le. cbn. rewrite B, D. exact T.
  - intros b B. apply in_map_iff in B as ([p c] & <- & T).
    destruct (Keys _ _ T) as (C & R & _). auto.
Qed.

(** ## Sources and byte ranges

    Both passes collect their source checks before they visit the blocks.
    A candidate in a root bucket identifies one instruction and records
    the displacement of its pointer from that root. *)

(** Sorting and grouping the source entries retain the root key that accompanied
    each candidate. *)
Local Lemma bucket_origin ps root ss s :
  nm_find root (group_renew_sources ps) = Some ss -> In s ss -> In (root,s) ps.
Proof.
  unfold group_renew_sources. set (collect := fun _ _ => _) in *.
  destruct (fold_left collect ps ([], nm_empty)) as [keys buckets] eqn:E.
  set (ok := fun m => forall k xs x, nm_find k m = Some xs -> In x xs -> In (k,x) ps).
  assert (Raw : ok buckets).
  { assert (F : forall rest ks m, (forall p, In p rest -> In p ps) -> ok m ->
        ok (snd (fold_left collect rest (ks,m)))).
    { induction rest as [|[k x] rest IH]; intros ks m Sub H; [exact H|].
      cbn [fold_left collect]. destruct (nm_find k m) as [old|] eqn:O;
        apply IH; try (intros p T; apply Sub; now right);
        intros j ys y J Y; rewrite nm_find_add in J;
        destruct (name_eqb j k) eqn:K; try (eapply H; eassumption);
        apply term_eqb_eq in K; subst j; injection J as <-; destruct Y as [<-|Y];
        try contradiction; try (apply Sub; now left); eapply H; eassumption. }
    specialize (F ps [] nm_empty ltac:(auto) ltac:(intros k xs x T; rewrite nm_find_empty in T; discriminate)).
    now rewrite E in F. }
  apply (CheckReuseProof.fold_members _ ok _ _ Raw).
  intros k _ m H j ys y J Y. destruct (nm_find k m) as [old|] eqn:O; [|eapply H; eassumption].
  rewrite nm_find_add in J. destruct (name_eqb j k) eqn:K; [|eapply H; eassumption].
  apply term_eqb_eq in K. subst j. injection J as <-. eapply H; [exact O|].
  eapply Permutation_in; [apply msort_perm|exact Y].
Qed.

(** A candidate records the range and alignment of its defining check. *)
Local Definition source_inst s o r :=
  renewal_check o = Some (rs_lo s, rs_hi s, r, rs_al s).

(** A source site identifies its block and instruction index as well as the
    instruction found there. *)
Local Definition source_site bs s := exists b j o r,
  In b bs /\ b_label b = rs_label s /\ rs_idx s = Z.of_nat j /\
  nth_error (b_insts b) j = Some (Let (rs_q s) A o [Tmp (rs_p s)]) /\ source_inst s o r.

(** Both temporaries have one definition, and the pointer has the recorded offset
    from its root. *)
Local Definition indexed_source info root s :=
  (count_of (ni_defs info) (rs_q s) = 1)%nat /\
  (count_of (ni_defs info) (rs_p s) = 1)%nat /\
  exists base, base_of info (Tmp (rs_p s)) = (base, rs_k s) /\ root_key base = root.

(** The block scan records the index of each check relative to its starting index. *)
Local Lemma block_candidate info depth l ins idx root s :
  In (root,s) (block_renew_pairs info depth l idx ins) ->
  indexed_source info root s /\ rs_label s = l /\ exists j o r,
  rs_idx s = idx + Z.of_nat j /\
  nth_error ins j = Some (Let (rs_q s) A o [Tmp (rs_p s)]) /\ source_inst s o r.
Proof.
  revert idx. induction ins as [|i ins IH]; intros idx H; [contradiction|].
  cbn [block_renew_pairs] in H. apply in_app_or in H as [H|H].
  - destruct i as [q k o args| | | | | | | | | |]; try contradiction.
    destruct k; try contradiction. destruct args as [|p [|]]; try contradiction.
    destruct (renewal_check o) as [[[[lo hi] r] al]|] eqn:O; [|contradiction].
    destruct p as [n| |]; try contradiction. unfold single_source in H.
    destruct ((_ =? 1)%nat && (_ =? 1)%nat) eqn:C; [|contradiction].
    destruct (base_of info (Tmp n)) as [base d] eqn:B.
    destruct H as [H|[]]. injection H as <- <-.
    apply andb_true_iff in C as [Q P0]. apply Nat.eqb_eq in Q,P0.
    split; [repeat split; eauto|]. split; [reflexivity|].
    exists 0%nat, o, r. split; [cbn; lia|]. easy.
  - destruct (IH _ H) as (C & L & j & o & r & J & N & O).
    split; [exact C|]. split; [exact L|]. exists (S j), o, r. split; [lia|easy].
Qed.

(** A source returned by the index satisfies the definition counts and occurs at
    its recorded site. *)
Local Lemma candidates_spec info bs depths root ss s :
  nm_find root (renew_sources info bs depths) = Some ss -> In s ss ->
  indexed_source info root s /\ source_site bs s.
Proof.
  intros M I0. apply (bucket_origin _ _ _ _ M) in I0.
  apply in_flat_map in I0 as (b & B & H). destruct (nm_find (b_label b) depths) as [d|]; [|contradiction].
  destruct (block_candidate _ _ _ _ _ _ _ H) as (C & L & j & o & r & J & N & O).
  split; [exact C|]. exists b,j,o,r. cbn in J. auto.
Qed.

(** The difference between the two offsets in a root bucket gives the distance
    that the refinement checker computes. *)
Local Lemma roots_related info p base k s :
  base_of info p = (base,k) -> indexed_source info (root_key base) s ->
  related info p (Tmp (rs_p s)) = Some (k - rs_k s).
Proof.
  intros B (_ & _ & root & S0 & K).
  assert (root = base) as -> by (destruct root, base; inversion K; reflexivity).
  unfold related. destruct (value_eqb p (Tmp (rs_p s))) eqn:E.
  - destruct p as [n| |]; try discriminate. apply term_eqb_eq in E. subst n.
    rewrite B in S0. injection S0 as <-. now rewrite Z.sub_diag.
  - rewrite B, S0. destruct base; cbn; rewrite ?name_eqb_refl, ?Z.eqb_refl; reflexivity.
Qed.

(** The search requires a dominating source whose proof name has survived all
    earlier edits. *)
Local Definition qualifies doms (removed : nmap unit) l idx s :=
  nm_mem (rs_q s) removed = false /\ source_dominates doms (rs_label s) (rs_idx s) l idx = true.

(** The chosen source supplies a single span that covers the requested access at
    the computed distance. *)
Local Lemma single_choice dist once doms removed ss l idx p k lo hi r al q :
  find_renew_source dist once doms removed ss l idx p k lo hi r al = Some q ->
  exists s d, In s ss /\ qualifies doms removed l idx s /\ q = rs_q s /\
    d = k - rs_k s /\ (dist = RNZero -> d = 0) /\
    pointer_distance once p (Tmp (rs_p s)) = Some d /\
    subsumes (rs_lo s) (rs_hi s) Write (rs_al s) (lo+d) (hi+d) r al = true.
Proof.
  intro F. apply HalfCheckProof.first_some_spec in F as (s & S0 & E).
  destruct (nm_mem (rs_q s) removed) eqn:M; [discriminate|].
  destruct (match dist with RNZero => if k =? rs_k s then Some 0 else None
              | _ => Some (k - rs_k s) end) as [d|] eqn:D; [|discriminate].
  cbn beta iota zeta in E. destruct (source_dominates doms (rs_label s) (rs_idx s) l idx &&
    subsumes (rs_lo s) (rs_hi s) Write (rs_al s) (lo+d) (hi+d) r al) eqn:A0; [|discriminate].
  destruct (pointer_distance once p (Tmp (rs_p s))) as [v|] eqn:P0; [|discriminate].
  destruct (v =? d) eqn:V in E; [|discriminate]. apply Z.eqb_eq in V. subst v.
  injection E as <-. apply andb_true_iff in A0 as [Dom Sub].
  exists s,d. unfold qualifies. repeat split; auto; destruct dist; try congruence;
    destruct (k =? rs_k s) eqn:K; try discriminate; apply Z.eqb_eq in K; injection D as <-; lia.
Qed.

(** The low and high sources bound opposite ends of the target span. Either source
    can supply the alignment. *)
Local Definition hull_span (lo hi al dl dh : Z) sl sh :=
  let e := lo + dl - rs_lo sl in let f := rs_hi sh - hi - dh in
  (0 <=? e) && (e <=? 2 ^ 62) && (0 <=? f) && (f <=? 2 ^ 62) && (hi-lo <=? 2 ^ 62)
    && (((rs_al sl mod al =? 0) && (e mod al =? 0)) ||
        ((rs_al sh mod al =? 0) && ((lo + dh - rs_lo sh) mod al =? 0))).

(** Both members of a successful pair qualify at the target site and jointly
    satisfy the validator's hull test. *)
Local Lemma hull_choice ss removed idx l doms once p k lo hi al ql qh :
  hull_pair ss removed idx l doms once p k lo hi al = Some (ql,qh) ->
  exists sl sh, In sl ss /\ In sh ss /\ qualifies doms removed l idx sl /\ qualifies doms removed l idx sh /\
    ql = rs_q sl /\ qh = rs_q sh /\
    pointer_distance once p (Tmp (rs_p sl)) = Some (k-rs_k sl) /\
    pointer_distance once p (Tmp (rs_p sh)) = Some (k-rs_k sh) /\
    hull_span lo hi al (k-rs_k sl) (k-rs_k sh) sl sh = true.
Proof.
  unfold hull_pair. destruct (negb _) eqn:Width; [discriminate|].
  apply negb_false_iff, andb_true_iff in Width as [_ Width].
  intro E. apply HalfCheckProof.first_some_spec in E as ([[[nl dl] lol] all_] & L & E).
  apply HalfCheckProof.first_some_spec in E as ([[[nh dh] loh] alh] & H & E).
  apply in_flat_map in L as (sl & Low & L). apply in_flat_map in H as (sh & High & H).
  destruct (negb _ && source_dominates _ _ _ _ _) eqn:Ql in L; [|contradiction].
  destruct (negb _ && source_dominates _ _ _ _ _) eqn:Qh in H; [|contradiction].
  destruct ((_ <=? _) && (_ <=? _)) eqn:El in L; [|contradiction].
  destruct ((_ <=? _) && (_ <=? _)) eqn:Eh in H; [|contradiction].
  destruct (pointer_distance once p (Tmp (rs_p sl))) as [v|] eqn:Pl; [|contradiction].
  destruct (pointer_distance once p (Tmp (rs_p sh))) as [u|] eqn:Ph; [|contradiction].
  destruct (v =? _) eqn:Vl in L; [|contradiction]. destruct (u =? _) eqn:Vh in H; [|contradiction].
  apply Z.eqb_eq in Vl,Vh. subst v u.
  destruct L as [L|[]], H as [H|[]]. injection L as <- <- <- <-. injection H as <- <- <- <-.
  destruct (_ || _) eqn:Al in E; [|discriminate]. injection E as <- <-.
  apply andb_true_iff in Ql as [Nl Dl], Qh as [Nh Dh], El as [E1 E2], Eh as [H1 H2].
  apply negb_true_iff in Nl,Nh. exists sl,sh. unfold qualifies, hull_span.
  repeat split; auto. now rewrite E1,E2,H1,H2,Width,Al.
Qed.

(** ## Recording edits

    Both passes walk the same sequence of instruction positions. We record
    the source checks for each edit so that the final instruction can be
    compared with both the input check and the validator's source table. *)

(** The first pass chooses one source. The second pass searches for a pair and
    protects the proof names it receives. *)
Inductive pass_kind := One (dist : renew_distance) | Hull (used : nmap unit).
(** An authorization records the selected checks and the corresponding pointer
    distances. *)
Inductive authorization := FromOne (s : renew_src) (d : Z)
  | FromHull (sl sh : renew_src) (dl dh : Z).

(** Each replacement reads the proof names of its selected sources in operand
    order. *)
Local Definition origins a := match a with FromOne s _ => [s] | FromHull sl sh _ _ => [sl;sh] end.
(** The replacement retains the target pointer and the original check's bounds,
    rights, and alignment. *)
Local Definition new_check q p lo hi r al a :=
  match a with
  | FromOne s _ => Let q A (Renew lo hi r al) [Tmp (rs_q s);p]
  | FromHull sl sh _ _ => Let q A (RenewHull lo hi r al) [Tmp (rs_q sl);Tmp (rs_q sh);p]
  end.

(** The search establishes the pointer distances used by both the refinement
    checker and the validator. *)
Local Definition supports dist info once p lo hi r al a :=
  match a with
  | FromOne s d =>
      related info p (Tmp (rs_p s)) = Some d /\ (dist = RNZero -> d = 0) /\
      pointer_distance once p (Tmp (rs_p s)) = Some d /\
      subsumes (rs_lo s) (rs_hi s) Write (rs_al s) (lo+d) (hi+d) r al = true
  | FromHull sl sh dl dh =>
      dist = RNHull /\ related info p (Tmp (rs_p sl)) = Some dl /\
      related info p (Tmp (rs_p sh)) = Some dh /\
      pointer_distance once p (Tmp (rs_p sl)) = Some dl /\
      pointer_distance once p (Tmp (rs_p sh)) = Some dh /\ hull_span lo hi al dl dh sl sh = true
  end.

(** A visit includes the remaining instructions because the pass inspects the
    access immediately after a check. *)
Record visit := Visit { vl : name; vj : Z; vi : inst; tail_insts : list inst }.
(** Instruction indices increase by one on each visit within a block. *)
Local Fixpoint visits l j ins :=
  match ins with
  | [] => []
  | i :: rest => Visit l j i rest :: visits l (j+1) rest
  end.
(** Each pass visits the instructions of the reachable blocks in dominator
    preorder. *)
Local Definition itinerary doms bs :=
  flat_map (fun b => visits (b_label b) 0 (b_insts b)) (preorder_blocks doms bs).

(** Recording a replacement also marks the destination of the old check as
    removed. *)
Local Definition update (st : nmap unit * nmap inst) v q i :=
  (nm_add q tt (fst st), nm_add (site_key (vl v) (vj v)) i (snd st)).

(** One visit either keeps the tables or adds the replacement that its source
    search finds. *)
Local Definition decide kind info once doms (sources : nmap (list renew_src))
    (st : nmap unit * nmap inst) v :=
  match vi v, tail_insts v with
  | Let q A o [p], access :: _ =>
      match renewal_check o with
      | Some (lo,hi,r,al) =>
          let '(root,k) := base_of info p in
          let search := nm_find (root_key root) sources in
          match kind with
          | One dist =>
              if renewable_access access q then
                match search with
                | Some ss =>
                    match find_renew_source dist once doms (fst st) ss (vl v) (vj v) p k lo hi r al with
                    | Some n => update st v q (Let q A (Renew lo hi r al) [Tmp n;p])
                    | None => st end
                | None => st end
              else st
          | Hull used =>
              if negb (nm_mem q used) && renewable_access access q then
                match search with
                | Some ss =>
                    match hull_pair ss (fst st) (vj v) (vl v) doms once p k lo hi al with
                    | Some (nl,nh) => update st v q (Let q A (RenewHull lo hi r al) [Tmp nl;Tmp nh;p])
                    | None => st end
                | None => st end
              else st
          end
      | None => st end
  | _,_ => st end.

(** The scan starts with an empty removal set and an empty replacement table. *)
Local Definition record_edits kind info once doms sources path :=
  fold_left (decide kind info once doms sources) path (nm_empty,nm_empty).

(** Folding the decisions over one block computes the tables of the corresponding
    instruction pass. *)
Local Lemma visit_block kind info once doms sources l j rem ch ins :
  fold_left (decide kind info once doms sources) (visits l j ins) (rem,ch) =
  match kind with
  | One dist => pass1_insts dist info once doms sources l j rem ch ins
  | Hull used => hull_insts info once doms sources used l j rem ch ins end.
Proof.
  revert j rem ch. induction ins as [|i rest IH]; intros j rem ch; [now destruct kind|].
  cbn [visits fold_left]. destruct (decide _ _ _ _ _ _ _) as [rm cm] eqn:E. rewrite IH.
  unfold decide in E. cbn [vi vl vj tail_insts fst snd] in E.
  destruct kind; cbn [pass1_insts hull_insts];
    destruct i as [q cls o args| | | | | | | | | |]; try (injection E as <- <-; reflexivity);
    destruct cls; try (injection E as <- <-; reflexivity);
    destruct args as [|p [|]], rest as [|acc rest]; try (injection E as <- <-; reflexivity);
    destruct (renewal_check o) as [[[[lo hi] r] al]|]; try (injection E as <- <-; reflexivity);
    destruct (base_of info p) as [root k] eqn:B;
    cbn zeta in E;
    repeat match type of E with
    | context [if ?b then _ else _] => destruct b eqn:?
    | context [nm_find ?x ?m] => destruct (nm_find x m) as [bucket|] eqn:?
    | context [find_renew_source ?a ?b ?c ?d ?e ?f ?g ?h ?j0 ?k0 ?l0 ?m ?n] =>
        destruct (find_renew_source a b c d e f g h j0 k0 l0 m n) eqn:?
    | context [hull_pair ?a ?b ?c ?d ?e ?f ?g ?h ?j0 ?k0 ?l0] =>
        destruct (hull_pair a b c d e f g h j0 k0 l0) as [[nl nh]|] eqn:?
    end; cbn [update fst snd vl vj] in E; injection E as <- <-;
    repeat match goal with H : ?x = _ |- context [?x] => rewrite H end; reflexivity.
Qed.

(** Concatenating the block visits gives the same decisions as the pass's outer
    block loop. *)
Local Lemma pass_schedule kind info once doms sources bs st :
  fold_left (decide kind info once doms sources)
    (flat_map (fun b => visits (b_label b) 0 (b_insts b)) bs) st =
  fold_left (fun acc b => let '(rem,ch) := acc in
    match kind with
    | One dist => pass1_insts dist info once doms sources (b_label b) 0 rem ch (b_insts b)
    | Hull used => hull_insts info once doms sources used (b_label b) 0 rem ch (b_insts b) end) bs st.
Proof.
  revert st. induction bs as [|b bs IH]; intros [rem ch]; [reflexivity|].
  cbn [flat_map fold_left]. now rewrite fold_left_app, visit_block, IH.
Qed.

(** Applying the recorded decisions produces the blocks returned by the chosen
    pass. *)
Local Lemma recorded_result kind info once depths doms bs :
  (match kind with Hull used => used = renewing_readers bs | _ => True end) ->
  let sources := renew_sources info bs depths in
  let st := record_edits kind info once doms sources (itinerary doms bs) in
  apply_changes_blocks (snd st) bs =
  match kind with
  | One dist => renew_pass1 dist info once depths doms bs
  | Hull _ => hull_blocks info once depths doms bs end.
Proof.
  intros U sources st. unfold st, record_edits, itinerary. rewrite pass_schedule.
  destruct kind as [dist|used]; [unfold renew_pass1; now destruct (fold_left _ _ _)|].
  subst used.
  unfold hull_blocks. now destruct (fold_left _ _ _).
Qed.

(** An earlier instruction has a smaller block preorder number or a smaller index
    at the same preorder number. *)
Local Definition earlier doms l j m k :=
  rank doms l < rank doms m \/ (rank doms l = rank doms m /\ j < k).
(** The order on visits compares their instruction positions. *)
Local Definition visit_lt doms u v := earlier doms (vl u) (vj u) (vl v) (vj v).

(** Dominance places every qualifying source strictly before its target in the
    visit order. *)
Local Lemma source_earlier bs doms l j s :
  block_intervals bs = Some doms -> source_dominates doms (rs_label s) (rs_idx s) l j = true ->
  earlier doms (rs_label s) (rs_idx s) l j.
Proof.
  intros D. unfold source_dominates. destruct (name_eqb _ _) eqn:L.
  - apply term_eqb_eq in L. rewrite L. intros H. apply Z.ltb_lt in H. right; auto.
  - intro H. left. destruct bs as [|b bs]; [discriminate|].
    unfold rank. pose proof H as Inter. unfold dominates, dominates_by_interval in Inter.
    destruct (nm_find (rs_label s) doms) as [[p last]|] eqn:S0; [|discriminate].
    destruct (nm_find l doms) as [[p' last']|] eqn:B; [|discriminate].
    eapply strict_preorder; eauto. intro E. rewrite E, name_eqb_refl in L. discriminate.
Qed.

(** Two distinct reachable labels with ordered preorder numbers have strictly
    ordered numbers. *)
Local Lemma distinct_pre bs doms b c :
  block_intervals bs = Some doms -> is_reachable doms (b_label b) = true ->
  is_reachable doms (b_label c) = true -> b_label b <> b_label c ->
  pre_le doms b c -> rank doms (b_label b) < rank doms (b_label c).
Proof.
  destruct bs as [|b0 bs]; [discriminate|]. intros D R T N Le.
  pose proof (dominates_refl _ _ _ D _ R) as B. pose proof (dominates_refl _ _ _ D _ T) as C.
  unfold pre_le, pre_number in Le. unfold rank, dominates, dominates_by_interval in *.
  destruct (nm_find (b_label b) doms) as [[pb lb]|] eqn:E; [|discriminate].
  destruct (nm_find (b_label c) doms) as [[pc lc]|] eqn:F; [|discriminate].
  destruct (Z.eq_dec pb pc) as [->|]; [|lia]. exfalso. apply N.
  eapply dom_antisym; [exact D| |]; unfold dominates, dominates_by_interval; now rewrite E,F.
Qed.

(** Sorting the reachable blocks preserves the uniqueness of their labels. *)
Local Lemma preorder_unique doms bs : NoDup (map b_label bs) ->
  NoDup (map b_label (preorder_blocks doms bs)).
Proof.
  intro N. unfold preorder_blocks.
  eapply Permutation_NoDup; [apply Permutation_map, Permutation_map, Permutation_sym, msort_perm|].
  induction bs as [|b bs IH]; cbn [map flat_map]; [constructor|].
  inversion N as [|? ? Fresh Tail]; subst. destruct (nm_find (b_label b) doms) as [[p last]|];
    cbn [map app]; auto. constructor; auto.
  intro H. cbn [snd] in H. apply Fresh. apply in_map_iff in H as (c & <- & C). apply in_map.
  apply in_map_iff in C as ([j d] & <- & C). apply in_flat_map in C as (e & E & F).
  destruct (nm_find (b_label e) doms) as [[a z]|]; [|contradiction].
  destruct F as [F|[]]. now injection F as _ <-.
Qed.

(** Two sorted lists form a sorted concatenation when every element of the first
    precedes every element of the second. *)
Local Lemma sorted_join {X} (rel : X -> X -> Prop) xs ys :
  StronglySorted rel xs -> StronglySorted rel ys ->
  (forall x y, In x xs -> In y ys -> rel x y) -> StronglySorted rel (xs ++ ys).
Proof.
  intros Xs Ys. induction Xs; intro All; cbn [app]; auto. constructor.
  - apply IHXs. intros; apply All; auto using in_cons.
  - apply Forall_app. split; auto. apply Forall_forall. intros; apply All; auto using in_eq.
Qed.

(** A block visit identifies the instruction at the corresponding offset from the
    start of the scan. *)
Local Lemma visit_location : forall l ins j v, In v (visits l j ins) ->
  vl v = l /\ exists n, vj v = j + Z.of_nat n /\ nth_error ins n = Some (vi v).
Proof.
  intros l ins. induction ins as [|i ins IH]; intros j v H; [contradiction|].
  destruct H as [<-|H]; [split; [reflexivity|exists 0%nat; cbn; split; auto; lia]|].
  destruct (IH _ _ H) as (-> & n & J & N). split; [reflexivity|]. exists (S n). split; [lia|exact N].
Qed.

(** A block's visits follow its instruction order. *)
Local Lemma visits_sorted doms l ins j : StronglySorted (visit_lt doms) (visits l j ins).
Proof.
  revert j. induction ins as [|i ins IH]; intro j; constructor; auto.
  apply Forall_forall. intros v V. apply visit_location in V as (L & n & J & N).
  unfold visit_lt, earlier. cbn [vl vj]. rewrite L. right. split; lia.
Qed.

(** A complete traversal visits each instruction strictly before every instruction
    that follows it. *)
Local Lemma itinerary_sorted doms bs : block_intervals bs = Some doms -> NoDup (map b_label bs) ->
  StronglySorted (visit_lt doms) (itinerary doms bs).
Proof.
  intros D N. pose proof (preorder_unique doms bs N) as U.
  destruct (ordered_blocks doms bs) as [S0 Members]. unfold itinerary.
  induction S0 as [|b rest S0 IH A0]; [constructor|].
  inversion U as [|? ? Fresh Tail]; subst. cbn [flat_map]. apply sorted_join; [apply visits_sorted| |].
  - apply IH; auto. intros; apply Members; now right.
  - intros u v H V. apply in_flat_map in V as (c & C & V).
    apply visit_location in H as [L _], V as [M _].
    unfold visit_lt, earlier. rewrite L,M. left. apply (distinct_pre _ _ _ _ D).
    + apply Members; now left.
    + apply Members; now right.
    + intro E. apply Fresh; rewrite E. now apply in_map.
    + exact (proj1 (Forall_forall _ _) A0 c C).
Qed.

(** A block label and an instruction index locate an instruction in the function
    body. *)
Local Definition at_site bs l j i := exists b n, In b bs /\ b_label b = l /\
  j = Z.of_nat n /\ nth_error (b_insts b) n = Some i.

(** A list with distinct keys contains at most one element with a given key. *)
Local Lemma unique_key {X} (key : X -> name) xs : NoDup (map key xs) ->
  forall a b, In a xs -> In b xs -> key a = key b -> a = b.
Proof.
  induction xs as [|x xs IH]; intros N a b A0 B E; [contradiction|].
  inversion N as [|? ? Fresh T]; subst. destruct A0 as [<-|A0], B as [<-|B]; auto.
  - exfalso. apply Fresh. rewrite E. now apply in_map.
  - exfalso. apply Fresh. rewrite <- E. now apply in_map.
Qed.

(** A label and an index identify at most one instruction when block labels are
    unique. *)
Local Lemma site_unique bs l j i i' : NoDup (map b_label bs) ->
  at_site bs l j i -> at_site bs l j i' -> i = i'.
Proof.
  intros U (b & n & B & L & J & N) (c & m & C & M & K & P0).
  assert (b=c) as -> by (eapply unique_key; eauto; congruence).
  assert (n=m) as -> by lia. congruence.
Qed.

(** Each visit describes a site that actually holds the instruction being
    considered. *)
Local Lemma visiting_site doms bs v : In v (itinerary doms bs) -> at_site bs (vl v) (vj v) (vi v).
Proof.
  intro H. apply in_flat_map in H as (b & B & V).
  apply (proj2 (ordered_blocks doms bs)) in B as [B _].
  apply visit_location in V as (L & n & J & N).
  exists b,n. auto.
Qed.

(** The hull pass uses the hull distance mode even though its first pass searches
    for a single source. *)
Local Definition mode_of kind := match kind with One dist => dist | Hull _ => RNHull end.
(** The hull pass can replace a check only if the protected set omits its
    destination. *)
Local Definition writable kind q :=
  match kind with One _ => True | Hull used => nm_mem q used = false end.
(** The definition counts establish uniqueness for both the check and its pointer. *)
Local Definition known_source info bs s :=
  source_site bs s /\ (count_of (ni_defs info) (rs_q s) = 1)%nat /\
  (count_of (ni_defs info) (rs_p s) = 1)%nat.

(** A certificate connects the original instruction, the recorded replacement, and
    the checks that authorize the edit. *)
Local Definition certified kind info once (P0 : renew_src -> Prop) v q rep :=
  exists o p lo hi r al a,
    vi v = Let q A o [p] /\ renewal_check o = Some (lo,hi,r,al) /\
    rep = new_check q p lo hi r al a /\ writable kind q /\
    supports (mode_of kind) info once p lo hi r al a /\ Forall P0 (origins a).

(** A certificate survives any weakening of the requirement on its source checks. *)
Local Lemma certified_impl kind info once P0 P1 v q rep :
  (forall s, P0 s -> P1 s) -> certified kind info once P0 v q rep -> certified kind info once P1 v q rep.
Proof.
  intros F (o & p & lo & hi & r & al & a & E & O & R & W0 & Sup & Os).
  exists o,p,lo,hi,r,al,a. repeat split; auto. eapply Forall_impl; eauto.
Qed.

(** Every decision that writes an entry supplies a certificate using checks that
    are available at that visit. *)
Local Lemma decision_spec kind info once bs depths doms st v :
  let chosen := decide kind info once doms (renew_sources info bs depths) st v in
  chosen = st \/ exists q rep,
    chosen = update st v q rep /\ certified kind info once
      (fun s => known_source info bs s /\ qualifies doms (fst st) (vl v) (vj v) s) v q rep.
Proof.
  destruct v as [l j i rest]. cbn zeta. unfold decide. cbn [vi tail_insts vl vj].
  destruct i as [q cls o args| | | | | | | | | |]; try (left; reflexivity).
  destruct cls; try (left; reflexivity). destruct args as [|p [|]], rest as [|acc rest]; try (left; reflexivity).
  destruct (renewal_check o) as [[[[lo hi] r] al]|] eqn:O; [|now left].
  destruct (base_of info p) as [root k] eqn:B.
  pose (sources := renew_sources info bs depths). fold sources.
  destruct (nm_find (root_key root) sources) as [ss|] eqn:Bucket.
  2: { destruct kind; destruct (renewable_access acc q); try destruct (nm_mem q used); now left. }
  assert (Origin : forall s, In s ss -> known_source info bs s /\
    related info p (Tmp (rs_p s)) = Some (k-rs_k s)).
  { intros s I0. destruct (candidates_spec _ _ _ _ _ _ Bucket I0) as [C Site].
    split; [unfold known_source; unfold indexed_source in C; tauto|eapply roots_related; eauto]. }
  destruct kind as [dist|used].
  - destruct (renewable_access acc q); [|now left].
    destruct (find_renew_source dist once doms (fst st) ss l j p k lo hi r al) as [n|] eqn:F; [|now left].
    destruct (single_choice _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as (s & d & I0 & Q & -> & -> & Zero & Ptr & Sub).
    destruct (Origin _ I0) as [Src Rel]. right. eexists _,_. split; [reflexivity|].
    exists o,p,lo,hi,r,al,(FromOne s (k-rs_k s)). cbn [vi vl vj mode_of new_check origins writable supports].
    repeat split; try assumption; try constructor; auto.
  - destruct (negb (nm_mem q used) && renewable_access acc q) eqn:W0; [|now left].
    apply andb_true_iff in W0 as [W0 _]. apply negb_true_iff in W0.
    destruct (hull_pair ss (fst st) j l doms once p k lo hi al) as [[nl nh]|] eqn:F; [|now left].
    destruct (hull_choice _ _ _ _ _ _ _ _ _ _ _ _ _ F) as
      (sl & sh & Il & Ih & Ql & Qh & -> & -> & Pl & Ph & Span).
    destruct (Origin _ Il) as [Sl Rl], (Origin _ Ih) as [Sh Rh]. right. eexists _,_. split; [reflexivity|].
    exists o,p,lo,hi,r,al,(FromHull sl sh (k-rs_k sl) (k-rs_k sh)).
    cbn [vi vl vj mode_of new_check origins writable supports].
    repeat split; try assumption. constructor; [now split|constructor; [now split|constructor]].
Qed.

(** The source's label and index locate its entry in the edit table. *)
Local Definition source_key s := site_key (rs_label s) (rs_idx s).
(** The visit's label and index determine where a replacement will be written. *)
Local Definition visit_key v := site_key (vl v) (vj v).
(** Strictly ordered sites have different table keys. *)
Local Lemma separate_sites doms l j m k : earlier doms l j m k ->
  name_eqb (site_key l j) (site_key m k) = false.
Proof.
  intros H. destruct (name_eqb _ _) eqn:E; [|reflexivity]. apply term_eqb_eq in E.
  unfold site_key in E. injection E as -> ->. unfold earlier in H. lia.
Qed.

Section Recorded.
Context (kind : pass_kind) (info : names_info) (once : list (name * def))
        (bs : list block) (depths : nmap Z) (doms : nmap (Z*Z)).
Context (D : block_intervals bs = Some doms) (U : NoDup (map b_label bs)).
(** Every changed source site has its proof name in the removal set. *)
Local Definition marked (st : nmap unit * nmap inst) := forall s rep,
  known_source info bs s -> nm_find (source_key s) (snd st) = Some rep ->
  nm_mem (rs_q s) (fst st) = true.

(** A source remains at its original site and precedes every visit still to come. *)
Local Definition intact (ch : nmap inst) path v s :=
  known_source info bs s /\ source_dominates doms (rs_label s) (rs_idx s) (vl v) (vj v) = true /\
  nm_find (source_key s) ch = None /\
  forall future, In future path -> earlier doms (rs_label s) (rs_idx s) (vl future) (vj future).

(** Each edit in the table has a certificate whose sources remain intact. *)
Local Definition documented (st : nmap unit * nmap inst) path := forall key rep,
  nm_find key (snd st) = Some rep -> exists v q,
    key = visit_key v /\ at_site bs (vl v) (vj v) (vi v) /\
    certified kind info once (intact (snd st) path v) v q rep.

(** Updating the table marks the proof name belonging to the instruction at the
    edited site. *)
Local Lemma update_marked st v q rep : marked st -> at_site bs (vl v) (vj v) (vi v) ->
  (exists o p, vi v = Let q A o [p]) -> marked (update st v q rep).
Proof.
  intros M V (o & p & E) s i (Site & Q & P0) H.
  cbn [update fst snd] in *. rewrite nm_find_add in H. rewrite nm_mem_add.
  destruct (name_eqb (source_key s) (site_key (vl v) (vj v))) eqn:K.
  - apply term_eqb_eq in K. unfold source_key, site_key in K. injection K as L J.
    destruct Site as (b & n & os & r & B & Lb & Nj & N & Op).
    assert (S0 : at_site bs (vl v) (vj v) (Let (rs_q s) A os [Tmp (rs_p s)])).
    { exists b,n. split; [exact B|]. split; [congruence|]. split; congruence. }
    pose proof (site_unique _ _ _ _ _ U S0 V) as Eq. rewrite E in Eq. injection Eq as -> _ _.
    now rewrite name_eqb_refl.
  - apply orb_true_iff. right. eapply M; [unfold known_source; eauto|exact H].
Qed.

(** The scan preserves existing certificates because their sources precede the
    current visit. A new certificate refers only to earlier sources that the
    scan has kept. *)
Local Lemma scan_documented path st :
  StronglySorted (visit_lt doms) path ->
  (forall v, In v path -> at_site bs (vl v) (vj v) (vi v)) ->
  marked st -> documented st path ->
  documented (fold_left (decide kind info once doms (renew_sources info bs depths)) path st) [].
Proof.
  intro S0. revert st. induction S0 as [|v path Sorted IH Before]; intros st Sites M Book;
    [exact Book|]. cbn [fold_left].
  assert (Old : forall t, In t path -> at_site bs (vl t) (vj t) (vi t)) by
    (intros; apply Sites; now right).
  pose proof (Sites v (or_introl eq_refl)) as V.
  destruct (decision_spec kind info once bs depths doms st v) as [Skip|(q & rep & WriteEdit & C)].
  - rewrite Skip. apply IH; auto. intros key i F.
    destruct (Book _ _ F) as (t & n & K & T & Cert). exists t,n. repeat split; auto.
    eapply certified_impl; [|exact Cert]. intros s (S1 & Dom & N & Ord).
    unfold intact. repeat split; try assumption; try apply S1. intros; apply Ord; now right.
  - rewrite WriteEdit. apply IH; [exact Old| |].
    + eapply update_marked; [exact M|exact V|]. destruct C as (o & p & lo & hi & r & al & a & E & _).
      now exists o,p.
    + intros key i F. cbn [update snd] in F. rewrite nm_find_add in F.
      destruct (name_eqb key (site_key (vl v) (vj v))) eqn:K.
      * apply term_eqb_eq in K. injection F as <-. exists v,q. split; [exact K|]. split; [exact V|].
        eapply certified_impl; [|exact C]. intros s (Src & Clear & Dom).
        pose proof (source_earlier _ _ _ _ _ D Dom) as Prior.
        split; [exact Src|]. split; [exact Dom|]. split.
        -- cbn [snd update]. unfold source_key in *. rewrite nm_find_add, (separate_sites _ _ _ _ _ Prior).
           destruct (nm_find (site_key (rs_label s) (rs_idx s)) (snd st)) eqn:F; auto. specialize (M _ _ Src F). congruence.
        -- intros t T. pose proof (proj1 (Forall_forall _ _) Before t T) as Next.
           unfold visit_lt, earlier in *. lia.
      * destruct (Book _ _ F) as (t & n & Key & T & Cert). exists t,n. split; auto. split; [exact T|].
        eapply certified_impl; [|exact Cert]. intros s (Src & Dom & N & Ord).
        split; [exact Src|]. split; [exact Dom|]. split.
        -- cbn [snd update]. unfold source_key in *. rewrite nm_find_add, (separate_sites _ _ _ _ _ (Ord v (or_introl eq_refl))). exact N.
        -- intros; apply Ord; now right.
Qed.

(** Starting the scan with empty tables establishes a certificate for every final
    entry. *)
Local Lemma final_documented :
  documented (record_edits kind info once doms (renew_sources info bs depths) (itinerary doms bs)) [].
Proof.
  apply scan_documented.
  - now apply itinerary_sorted.
  - apply visiting_site.
  - intros s rep K H. rewrite nm_find_empty in H. discriminate.
  - intros key i H. rewrite nm_find_empty in H. discriminate.
Qed.
End Recorded.

(** ## Reading the rewritten blocks

    Applying the edit table preserves each block header and each
    instruction position. At a rewritten site the table supplies the
    old check, the new check, and the definition sites of its sources. *)

(** The relation compares instructions at a specified label and index. *)
Local Definition point_relation := name -> Z -> inst -> inst -> Prop.
(** A pair of blocks shares its header and length and relates the instructions at
    each index. *)
Local Definition block_pair (rel : point_relation) b c :=
  b_label b = b_label c /\ b_phis b = b_phis c /\ b_jump b = b_jump c /\
  length (b_insts b) = length (b_insts c) /\
  forall n i t, nth_error (b_insts b) n = Some i -> nth_error (b_insts c) n = Some t ->
    rel (b_label b) (Z.of_nat n) i t.
(** Corresponding blocks appear in the same order in both bodies. *)
Local Definition layout rel := Forall2 (block_pair rel).

(** A changed instruction records enough information to recover both the bounds
    check it replaces and the proofs that justify it. *)
Local Definition changed dist info once (P0 : renew_src -> Prop) q i t :=
  exists o p lo hi r al a, i = Let q A o [p] /\ renewal_check o = Some (lo,hi,r,al) /\
    t = new_check q p lo hi r al a /\ supports dist info once p lo hi r al a /\ Forall P0 (origins a).

(** Every source of a changed instruction has a check at its original site in both
    bodies. *)
Local Definition pass_edit kind info once doms bs cs : point_relation := fun l j i t =>
  i = t \/ exists q, writable kind q /\ changed (mode_of kind) info once
   (fun s => known_source info bs s /\ source_site cs s /\
      source_dominates doms (rs_label s) (rs_idx s) l j = true) q i t.

(** Applying the table changes exactly those instruction positions for which the
    pass recorded a replacement. *)
Local Lemma apply_nth l changes : forall ins j n,
  nth_error (apply_changes_insts l changes j ins) n =
  match nth_error ins n with
  | None => None
  | Some i => Some (match nm_find (site_key l (j+Z.of_nat n)) changes with
                    | Some t => t | None => i end) end.
Proof.
  induction ins as [|i ins IH]; intros j [|n]; try reflexivity.
  - cbn [apply_changes_insts nth_error]. rewrite Z.add_0_r. reflexivity.
  - cbn [apply_changes_insts nth_error]. rewrite IH.
    replace (j + Z.of_nat (S n)) with (j + 1 + Z.of_nat n) by lia. reflexivity.
Qed.

(** Replacing instructions in place preserves the length of the list. *)
Local Lemma apply_length l changes ins j : length (apply_changes_insts l changes j ins) = length ins.
Proof. revert j. induction ins; intros; cbn [apply_changes_insts length]; auto. Qed.

(** A source whose site has no recorded edit survives application of the table. *)
Local Lemma apply_source bs ch s : source_site bs s -> nm_find (source_key s) ch = None ->
  source_site (apply_changes_blocks ch bs) s.
Proof.
  intros (b & n & o & r & B & L & J & N & O) Clear.
  eexists (mkBlock (b_label b) (b_phis b) (apply_changes_insts (b_label b) ch 0 (b_insts b)) (b_jump b)), n,o,r. split; [apply in_map_iff; exists b; auto|].
  cbn [b_label b_insts]. repeat split; auto.
  rewrite apply_nth, N, Z.add_0_l, L, <- J. unfold source_key in Clear. now rewrite Clear.
Qed.

(** Each concrete pass produces the pointwise edits described by its certificates. *)
Local Lemma pass_layout kind info once bs depths doms :
  block_intervals bs = Some doms -> NoDup (map b_label bs) ->
  let st := record_edits kind info once doms (renew_sources info bs depths) (itinerary doms bs) in
  let cs := apply_changes_blocks (snd st) bs in layout (pass_edit kind info once doms bs cs) bs cs.
Proof.
  intros D U st cs. pose proof (final_documented kind info once bs depths doms D U) as Book.
  fold st in Book. unfold cs at 2.
  assert (All : forall xs, (forall b, In b xs -> In b bs) ->
    layout (pass_edit kind info once doms bs cs) xs (apply_changes_blocks (snd st) xs)).
  { induction xs as [|b xs IH]; intro Sub; constructor.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [symmetry; apply apply_length|]. intros n i t N T. cbn [b_insts] in T.
      rewrite apply_nth, N, Z.add_0_l in T.
      destruct (nm_find (site_key (b_label b) (Z.of_nat n)) (snd st)) as [w|] eqn:F; [|injection T; now left].
      injection T as ->. destruct (Book _ _ F) as (v & q & K & V & Cert).
      unfold visit_key, site_key in K. injection K as L J.
      assert (Site : at_site bs (vl v) (vj v) i).
      { exists b,n. split; [apply Sub; now left|]. auto. }
      assert (E : vi v = i) by (eapply site_unique; eauto).
      destruct Cert as (o & p & lo & hi & r & al & a & Old & O & New & W0 & Sup & Os).
      right. exists q. split; [exact W0|]. exists o,p,lo,hi,r,al,a.
      split; [congruence|]. split; [exact O|]. split; [exact New|]. split; [exact Sup|].
      eapply Forall_impl; [|exact Os]. intros s (Src & Dom & N0 & _).
      split; [exact Src|]. split; [apply apply_source; [apply Src|exact N0]|now rewrite L,J].
    - apply IH. intros; apply Sub; now right. }
  apply All. auto.
Qed.

(** Lists of equal length have elements at the same indices. *)
Local Lemma mate_nth {X Y} (xs : list X) (ys : list Y) n x :
  length xs = length ys -> nth_error xs n = Some x -> exists y, nth_error ys n = Some y.
Proof.
  intros L N. destruct (nth_error ys n) eqn:E; eauto.
  apply nth_error_None in E. assert (n < length xs)%nat by (apply nth_error_Some; congruence). lia.
Qed.

(** Every input site has a corresponding output instruction. *)
Local Lemma layout_forward rel bs cs l j i : layout rel bs cs -> at_site bs l j i ->
  exists t, at_site cs l j t /\ rel l j i t.
Proof.
  intros P0 (b & n & B & L & J & N). revert B.
  induction P0 as [|a c xs ys (Lab & Ph & Ju & Len & Pair) _ IH]; intros B; [contradiction|].
  destruct B as [<-|B].
  - destruct (mate_nth _ _ _ _ Len N) as [t T]. exists t. split.
    + exists c,n. split; [now left|]. repeat split; congruence.
    + subst l j. exact (Pair _ _ _ N T).
  - destruct (IH B) as (t & (d & m & M & Ld & K & T) & R). exists t.
    split; [exists d,m; auto using in_cons|exact R].
Qed.

(** Every output instruction has a corresponding input site. *)
Local Lemma layout_back rel bs cs l j t : layout rel bs cs -> at_site cs l j t ->
  exists i, at_site bs l j i /\ rel l j i t.
Proof.
  intros P0 (c & n & C & L & J & T). revert C.
  induction P0 as [|b a xs ys (Lab & Ph & Ju & Len & Pair) _ IH]; intros C; [contradiction|].
  destruct C as [<-|C].
  - destruct (mate_nth _ _ _ _ (eq_sym Len) T) as [i N]. exists i. split.
    + exists b,n. split; [now left|]. repeat split; congruence.
    + rewrite <- L, <- Lab, J. exact (Pair _ _ _ N T).
  - destruct (IH C) as (i & (d & m & M & Ld & K & N) & R). exists i.
    split; [exists d,m; auto using in_cons|exact R].
Qed.

(** The pass preserves the order of block labels. *)
Local Lemma layout_labels rel bs cs : layout rel bs cs -> map b_label bs = map b_label cs.
Proof.
  induction 1 as [|b c bs cs (L & _) T IH]; cbn; congruence.
Qed.

(** The control-flow graph depends only on block labels and jumps, which agree in
    the two layouts. *)
Local Lemma layout_intervals rel bs cs : layout rel bs cs -> block_intervals bs = block_intervals cs.
Proof.
  intro H. unfold block_intervals. assert (Cfg : func_cfg bs = func_cfg cs); [|now rewrite Cfg].
  destruct H as [|b c bs cs P0 T]; [reflexivity|].
  pose proof (Forall2_cons b c P0 T) as All.
  assert (Maps : forall (X : Type) (g : name -> jump -> X),
    map (fun b => g (b_label b) (b_jump b)) (b::bs) = map (fun c => g (b_label c) (b_jump c)) (c::cs)).
  { intros X g. clear -All. induction All as [|x y xs ys (L & _ & J & _) T IH]; cbn; congruence. }
  assert (Edges : flat_map (fun b => map (fun s => (s,b_label b)) (jump_succs (b_jump b))) (b::bs) =
    flat_map (fun c => map (fun s => (s,b_label c)) (jump_succs (b_jump c))) (c::cs)).
  { clear -All. induction All as [|x y xs ys (L & _ & J & _) T IH]; cbn [flat_map]; [reflexivity|now rewrite L,J,IH]. }
  unfold func_cfg. destruct P0 as (L & _).
  rewrite Edges, (Maps _ (fun l j => (l,jump_succs j))), (Maps _ (fun l _ => (l,@nil name))), L.
  reflexivity.
Qed.

(** The reader set contains every source that an emitted renewal uses. *)
Local Lemma readers_include bs l j q p lo hi r al a s :
  at_site bs l j (new_check q p lo hi r al a) -> In s (origins a) ->
  nm_mem (rs_q s) (renewing_readers bs) = true.
Proof.
  intros (b & n & B & _ & _ & N) S0. apply nth_error_In in N.
  unfold renewing_readers. match goal with |- context [fold_left ?add (b_insts _) _] => set (reader_step := add) end.
  assert (Keep : forall m i, nm_mem (rs_q s) m = true -> nm_mem (rs_q s) (reader_step m i) = true).
  { intros m i H. unfold reader_step. destruct i; try assumption. destruct k; try assumption.
    destruct o; try assumption; destruct args as [|[n1| |] [|v [|w [|]]]]; try assumption;
      try destruct v; rewrite ?nm_mem_add, ?H, ?orb_true_r; reflexivity. }
  assert (Keeps : forall ins m, nm_mem (rs_q s) m = true -> nm_mem (rs_q s) (fold_left reader_step ins m) = true).
  { induction ins; cbn [fold_left]; auto. }
  apply in_split in B as (pre & post & ->). rewrite fold_left_app. cbn [fold_left].
  apply (CheckReuseProof.fold_members _ (fun m => nm_mem (rs_q s) m = true)); [|auto].
  apply in_split in N as (front & back & ->). rewrite fold_left_app. cbn [fold_left]. apply Keeps.
  destruct a as [s1 d|sl sh dl dh]; cbn [origins In] in S0;
    repeat destruct S0 as [<-|S0]; try contradiction;
    cbn [new_check reader_step]; rewrite ?nm_mem_add, ?name_eqb_refl, ?orb_true_r; reflexivity.
Qed.

(** A source can be located by first identifying its instruction and then finding
    that instruction at its recorded site. *)
Local Lemma source_as_site bs s : source_site bs s <->
  exists o r, at_site bs (rs_label s) (rs_idx s) (Let (rs_q s) A o [Tmp (rs_p s)]) /\ source_inst s o r.
Proof.
  split.
  - intros (b & n & o & r & B & L & J & N & Op). exists o,r. split; [now exists b,n|exact Op].
  - intros (o & r & (b & n & B & L & J & N) & Op). now exists b,n,o,r.
Qed.

(** Every check available as a source after a pass was already a check before it. *)
Local Lemma source_before_pass kind info once doms bs cs s :
  layout (pass_edit kind info once doms bs cs) bs cs -> source_site cs s -> source_site bs s.
Proof.
  intros H S0. apply source_as_site in S0 as (o & r & Site & Op).
  destruct (layout_back _ _ _ _ _ _ H Site) as (i & I0 & [E|(q & _ & op0 & p & lo & hi & r0 & al & a & _ & _ & E & _)]).
  - apply source_as_site. exists o,r. now rewrite <- E.
  - destruct a; cbn [new_check] in E; injection E as _ -> _; discriminate Op.
Qed.

(** The protected set keeps a first-pass renewal's source available throughout the
    hull pass. *)
Local Lemma keep_read_source used info once doms bs cs s :
  layout (pass_edit (Hull used) info once doms bs cs) bs cs ->
  nm_mem (rs_q s) used = true -> source_site bs s -> source_site cs s.
Proof.
  intros H Read S0. apply source_as_site in S0 as (o & r & Site & Op).
  destruct (layout_forward _ _ _ _ _ _ H Site) as (t & T & [E|(q & W0 & op0 & p & lo & hi & r0 & al & a & E & _)]).
  - apply source_as_site. exists o,r. now rewrite E.
  - injection E as E _ _. cbn [writable] in W0. congruence.
Qed.

(** The intermediate instruction at each index connects the edits of two
    successive passes. *)
Local Lemma layout_compose (R0 R1 R2 : point_relation) bs cs ds :
  layout R0 bs cs -> layout R1 cs ds ->
  (forall l j i u t, at_site cs l j u -> R0 l j i u -> R1 l j u t -> R2 l j i t) ->
  layout R2 bs ds.
Proof.
  intros H K F. revert ds K F. induction H as [|b c bs cs (L & P0 & J & N & A0) _ IH];
    intros ds K F; inversion K as [|c' d cs' ds' P1 T]; subst; constructor.
  - destruct P1 as (L1 & Ph1 & J1 & N1 & A1). repeat split; try congruence.
    intros n i t Ni Nt. destruct (mate_nth _ _ _ _ N Ni) as [u Nu].
    apply (F _ _ _ u); [exists c,n; auto using in_eq|eauto|rewrite L; eauto].
  - apply IH; [exact T|]. intros l j i u t (d0 & n & B & Ld & Nj & Nu).
    apply F. exists d0,n. auto using in_cons.
Qed.

(** The hull mode admits the single-source distances used by its first pass. *)
Local Lemma supports_pass dist info once p lo hi r al a :
  supports (renew_distance_pass dist) info once p lo hi r al a -> supports dist info once p lo hi r al a.
Proof.
  destruct dist; try easy. destruct a; cbn [supports renew_distance_pass]; intuition discriminate.
Qed.

(** A changed instruction keeps its certificate when the target mode and the
    source requirements admit the same authorization. *)
Local Lemma change_lift dist dist' info once (P0 P1 : renew_src -> Prop) q i t :
  (forall p lo hi r al a, supports dist info once p lo hi r al a -> supports dist' info once p lo hi r al a) ->
  (forall a p lo hi r al s, t = new_check q p lo hi r al a -> In s (origins a) -> P0 s -> P1 s) ->
  changed dist info once P0 q i t -> changed dist' info once P1 q i t.
Proof.
  intros M F (o & p & lo & hi & r & al & a & E & O & New & Sup & Os).
  exists o,p,lo,hi,r,al,a. split; auto. split; auto. split; auto. split; auto.
  apply Forall_forall. intros s S0. eapply F; eauto. exact (proj1 (Forall_forall _ _) Os _ S0).
Qed.

(** A first-pass renewal keeps its sources through the hull pass. Each new hull
    renewal refers to checks present in the original input. *)
Local Lemma passes_compose info once doms bs cs ds :
  layout (pass_edit (One RNAny) info once doms bs cs) bs cs ->
  layout (pass_edit (Hull (renewing_readers cs)) info once doms cs ds) cs ds ->
  layout (pass_edit (One RNHull) info once doms bs ds) bs ds.
Proof.
  intros OnePass HullPass. eapply layout_compose; [exact OnePass|exact HullPass|].
  intros l j i u t Site First Second. destruct Second as [<-|(q & _ & Change)].
  - destruct First as [Eq|(q & _ & Change)]; [now left|]. right. exists q. split; [easy|].
    eapply change_lift; [apply (supports_pass RNHull)| |exact Change].
    intros a p lo hi r al s New I0 (Src & SiteS & Dom). split; [exact Src|]. split; auto.
    eapply keep_read_source; [exact HullPass| |exact SiteS]. rewrite New in Site.
    eapply readers_include; eauto.
  - assert (Eq : i = u).
    { destruct First as [E|(n & _ & o & p & lo & hi & r & al & a & _ & _ & New & _)]; auto.
      destruct Change as (o' & p' & lo' & hi' & r' & al' & a' & E & Op & _).
      subst u. destruct a; cbn [new_check] in E; injection E as _ E _; subst o'; discriminate. }
    subst i. right. exists q. split; [easy|].
    eapply change_lift; [intros; eassumption| |exact Change].
    intros a p lo hi r al s New I0 ((SiteS & Q & P0) & SiteD & Dom).
    split; [|easy]. split; [eapply source_before_pass; eauto|auto].
Qed.

(** A pair of functions shares its signature and satisfies the block layout
    relation. *)
Local Definition function_pair rel f g :=
  fn_name f = fn_name g /\ fn_linkage f = fn_linkage g /\ fn_ret f = fn_ret g /\
  fn_params f = fn_params g /\ layout rel (fn_blocks f) (fn_blocks g).

(** The final certificate uses the original function's name index and single
    definitions. *)
Local Definition output_edit dist f g doms :=
  pass_edit (One dist) (build_names_info f) (single_definitions f) doms (fn_blocks f) (fn_blocks g).

(** An unchanged function satisfies every site relation that relates an
    instruction to itself. *)
Local Lemma identity_layout (rel : point_relation) bs : (forall l j i, rel l j i i) -> layout rel bs bs.
Proof.
  intro Refl. induction bs as [|b bs IH]; constructor; auto. repeat split; auto.
  intros n i t I0 T. assert (i=t) as -> by congruence. apply Refl.
Qed.

(** Every changed function has dominator intervals and a certificate for every
    rewritten instruction. *)
Local Lemma function_edits dist f : let g := renew_checks_func dist f in
  (g = f) \/ exists doms, block_intervals (fn_blocks f) = Some doms /\ setjmp_func f = false /\
    function_pair (output_edit dist f g doms) f g.
Proof.
  intros g. unfold g, renew_checks_func. destruct (setjmp_func f || negb _) eqn:Early; [now left|].
  apply orb_false_iff in Early as [NoJ Unique]. apply negb_false_iff, PizlonateProof.nodup_names in Unique.
  destruct (dom_depths_intervals (fn_blocks f)) as [[depths doms]|] eqn:Tables; [|now left].
  pose proof (depth_intervals _ _ _ Tables) as D. rewrite single_definitions_fast_eq.
  set (info := build_names_info f). set (once := single_definitions f). set (bs := fn_blocks f) in *.
  set (cs := renew_pass1 (renew_distance_pass dist) info once depths doms bs).
  assert (P1 : layout (pass_edit (One (renew_distance_pass dist)) info once doms bs cs) bs cs).
  { pose proof (pass_layout (One (renew_distance_pass dist)) info once bs depths doms D Unique) as H.
    cbv zeta in H. rewrite recorded_result in H by easy. exact H. }
  right. exists doms. split; [exact D|]. split; [exact NoJ|].
  unfold function_pair, output_edit. cbn [fn_name fn_linkage fn_ret fn_params fn_blocks].
  repeat split; try reflexivity. fold bs info once.
  destruct dist; [exact P1|exact P1|].
  eapply passes_compose; [exact P1|].
  pose proof (layout_intervals _ _ _ P1) as DC. rewrite D in DC.
  rewrite (layout_labels _ _ _ P1) in Unique.
  pose proof (pass_layout (Hull (renewing_readers cs)) info once cs depths doms (eq_sym DC) Unique) as H.
  cbv zeta in H. rewrite recorded_result in H by easy. exact H.
Qed.

(** ## Executable refinement

    The refinement checker indexes the plain heap checks in the input
    function. Each source in a renewal certificate has a single definition,
    so its table entry still identifies the same pointer. *)

(** A restriction that holds throughout the function holds at every instruction
    site. *)
Local Lemma body_at f test l j i : body_all test f = true -> at_site (fn_blocks f) l j i -> test i = true.
Proof.
  intros H (b & n & B & _ & _ & N).
  exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) H b B) i (nth_error_In _ _ N)).
Qed.

(** The pass and the validator count definitions of a temporary from the same
    list. *)
Local Lemma count_once f n :
  once_has (single_definitions f) n = (count_of (ni_defs (build_names_info f)) n =? 1)%nat.
Proof.
  rewrite CheckReuseProof.once_count, CheckReuseProof.build_def_count, CheckReuseProof.rows_length. reflexivity.
Qed.

(** A let instruction in the body contributes its destination and defining
    instruction to the definition table. *)
Local Lemma def_member f b q k o args : In b (fn_blocks f) -> In (Let q k o args) (b_insts b) ->
  In (q,DInst (Let q k o args)) (all_defs f).
Proof.
  intros B I0. unfold all_defs. apply in_or_app. right. apply in_flat_map. exists b. split; auto.
  apply in_or_app. right. apply in_flat_map. exists (Let q k o args). split; [assumption|now left].
Qed.

(** The refinement checker's table returns the source pointer because the source
    check is its proof name's only definition. *)
Local Lemma checker_source f s : body_all plain_op f = true -> known_source (build_names_info f) (fn_blocks f) s ->
  nm_find (rs_q s) (single_checks_map (build_names_info f) (fn_blocks f)) = Some (Tmp (rs_p s)).
Proof.
  intros Plain ((b & n & o & r & B & L & J & N & O) & Q & P0).
  assert (IsPlain : plain_op (Let (rs_q s) A o [Tmp (rs_p s)]) = true).
  { eapply body_at; [exact Plain|]. now exists b,n. }
  unfold source_inst in O. destruct o; try discriminate. injection O as -> -> -> ->.
  apply nth_error_In in N. set (chk := Let _ _ _ _) in N.
  assert (Unique : forall b0 p0 lo0 hi0 r0 al0, In b0 (fn_blocks f) ->
    In (Let (rs_q s) A (Check lo0 hi0 r0 al0) [p0]) (b_insts b0) -> p0 = Tmp (rs_p s)).
  { intros. assert (K : once_has (single_definitions f) (rs_q s) = true) by
      (rewrite count_once,Q; reflexivity).
    pose proof (HalfCheckProof.once_unique_def _ _ _ _ K (def_member _ _ _ _ _ _ B N)
      (def_member _ _ _ _ _ _ H H0)) as E. now injection E. }
  unfold single_checks_map. match goal with |- context [fold_left ?put1 (b_insts _) _] => set (put_check := put1) end.
  set (ok := fun m => nm_find (rs_q s) m = Some (Tmp (rs_p s))).
  assert (Keep : forall b0 i m, In b0 (fn_blocks f) -> In i (b_insts b0) -> ok m -> ok (put_check m i)).
  { intros b0 i m Hb Hi H. unfold put_check. destruct i as [dst k o args| | | | | | | | | |]; try exact H. destruct k; try exact H.
    destruct o; try exact H. destruct args as [|p [|]]; try exact H.
    destruct (single_source _ _ _); [|exact H]. unfold ok. rewrite nm_find_add.
    destruct (name_eqb (rs_q s) dst) eqn:E; [|exact H].
    apply term_eqb_eq in E. subst dst. f_equal. eapply Unique; eauto. }
  assert (Keeps : forall bs m, (forall b0, In b0 bs -> In b0 (fn_blocks f)) -> ok m ->
      ok (fold_left (fun m b0 => fold_left put_check (b_insts b0) m) bs m)).
  { intros bs m Sub M. apply CheckReuseProof.fold_members; [exact M|]. intros b0 Hb m0 M0.
    apply CheckReuseProof.fold_members; [exact M0|]. eauto. }
  destruct (in_split _ _ B) as (pre & post & Seq). rewrite Seq, fold_left_app. cbn [fold_left]. apply Keeps.
  - intros b0 Hb. rewrite Seq. apply in_or_app; right; now right.
  - destruct (in_split _ _ N) as (xs & ys & Ins). rewrite Ins, fold_left_app. cbn [fold_left].
    apply CheckReuseProof.fold_members.
    + unfold ok, put_check, chk, single_source. rewrite Q,P0. cbn [Nat.eqb andb].
      now rewrite nm_find_add, name_eqb_refl.
    + intros i Hi m H. eapply Keep; [exact B|rewrite Ins; apply in_or_app; right; now right|exact H].
Qed.

(** Comparing a parameter list with itself preserves its classes and names. *)
Local Lemma param_refl ps :
  forall2b (fun a b : class * name => class_eqb (fst a) (fst b) && name_eqb (snd a) (snd b)) ps ps = true.
Proof.
  apply HalfCheckProof.forall2b_refl. intros [k n]. cbn [fst snd]. rewrite name_eqb_refl. now destruct k.
Qed.

(** A pairwise boolean test accepts equal-length lists when it accepts the
    elements at each index. *)
Local Lemma lists_test {X} (test : X -> X -> bool) xs ys :
  length xs = length ys ->
  (forall n x y, nth_error xs n = Some x -> nth_error ys n = Some y -> test x y = true) ->
  forall2b test xs ys = true.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Len P0; try discriminate; [reflexivity|].
  cbn [forall2b]. rewrite (P0 0%nat x y eq_refl eq_refl). apply IH; [now injection Len|].
  intros n. apply (P0 (S n)).
Qed.

(** Each certified edit passes the executable instruction comparison. *)
Local Lemma refines_point dist f g doms l j i t :
  body_all plain_op f = true -> plain_op i = true -> output_edit dist f g doms l j i t ->
  renew_refines_inst_b dist (build_names_info f) (single_checks_map (build_names_info f) (fn_blocks f)) i t = true.
Proof.
  intros Plain IsPlain [<-|(q & _ & o & p & lo & hi & r & al & a & -> & O & -> & Sup & Os)].
  - unfold renew_refines_inst_b. now rewrite term_eqb_refl.
  - destruct o; try discriminate. injection O as -> -> -> ->.
    unfold renew_refines_inst_b. apply orb_true_iff. right.
    assert (P : value_eqb p p = true) by (destruct p; cbn; auto using name_eqb_refl, Z.eqb_refl).
    assert (R : rights_eqb r r = true) by (destruct r; reflexivity).
    assert (Src : forall s, In s (origins a) ->
      nm_find (rs_q s) (single_checks_map (build_names_info f) (fn_blocks f)) = Some (Tmp (rs_p s))).
    { intros s H. destruct (proj1 (Forall_forall _ _) Os s H) as [K _]. now apply checker_source. }
    destruct a as [s d|sl sh dl dh]; cbn [new_check] in *.
    + destruct Sup as (Rel & Zero & _). rewrite (Src s (or_introl eq_refl)), Rel.
      rewrite name_eqb_refl,!Z.eqb_refl,P,R. destruct dist; try reflexivity. now rewrite Zero.
    + cbn [mode_of] in Sup. destruct Sup as (-> & Rl & Rh & _).
      rewrite (Src sl (or_introl eq_refl)), (Src sh (or_intror (or_introl eq_refl))), Rl,Rh.
      now rewrite name_eqb_refl,!Z.eqb_refl,P,R.
Qed.

(** The checker accepts a function once it has compared the shared header and all
    corresponding blocks. *)
Local Lemma refines_func dist f : body_all plain_op f = true ->
  renew_refines_item_b dist (IFunc f) (IFunc (renew_checks_func dist f)) = true.
Proof.
  intro Plain. remember (renew_checks_func dist f) as g eqn:G.
  assert (Pair : exists doms, function_pair (output_edit dist f g doms) f g).
  { destruct (function_edits dist f) as [E|(doms & _ & _ & P0)].
    - rewrite G,E. exists nm_empty. repeat split; apply identity_layout; intros; now left.
    - subst g. eauto. }
  destruct Pair as (doms & Name & Link & Ret & Params & Bs).
  cbn [renew_refines_item_b]. rewrite <- Name, <- Link, <- Ret, <- Params, name_eqb_refl, !term_eqb_refl, param_refl.
  cbn [andb].
  assert (Blocks : forall xs ys, layout (output_edit dist f g doms) xs ys ->
    forallb (fun b => forallb plain_op (b_insts b)) xs = true ->
    forall2b (renew_refines_block_b dist (build_names_info f) (single_checks_map (build_names_info f) (fn_blocks f))) xs ys = true).
  { intros xs ys B AllPlain.
  induction B as [|b c bs cs (L & Ph & J & Len & Points) _ IH];
    cbn [forall2b forallb] in *; [reflexivity|].
  apply andb_true_iff in AllPlain as [Pb Tail].
  specialize (IH Tail). unfold renew_refines_module_b, renew_checks_module in IH. rewrite IH, andb_true_r. unfold renew_refines_block_b. rewrite <- L, <- Ph, <- J, name_eqb_refl,!term_eqb_refl.
  rewrite HalfCheckProof.forall2b_refl by (intro; apply term_eqb_refl). cbn [andb]. rewrite andb_true_r.
  apply lists_test; [exact Len|]. intros n i t I0 T.
  eapply refines_point; [|exact (proj1 (forallb_forall _ _) Pb i (nth_error_In _ _ I0))|eapply Points; eauto].
  exact Plain. }
  apply Blocks; assumption.
Qed.

(** The executable checker accepts each module that renewal produces
    from input without scheduled checks. *)
Theorem renew_checks_refines_b : forall dist md, no_check_ahead_module md = true ->
  renew_refines_module_b dist md (renew_checks_module dist md) = true.
Proof.
  intros dist md. induction md as [|it md IH]; [reflexivity|].
  cbn [no_check_ahead_module all_instructions forallb]. intros H. apply andb_true_iff in H as [Head Tail].
  cbn [renew_refines_module_b renew_checks_module map forall2b]. specialize (IH Tail). unfold renew_refines_module_b, renew_checks_module in IH. rewrite IH, andb_true_r.
  destruct it; try apply term_eqb_refl. apply refines_func. exact Head.
Qed.

(** ## Structure and single definitions

    The validator inspects different parts of each instruction when it
    computes control flow, register classes, and pointer arithmetic.
    Both renewal forms preserve the parts that those computations read. *)

(** The optional early bound distinguishes a scheduled check from an ordinary one. *)
Local Definition old_check q (ahi : option Z) lo hi r al p :=
  Let q A (match ahi with Some h => CheckAhead lo hi r al h | None => Check lo hi r al end) [p].
(** The instruction relation retains the fields shared by the original and renewed
    checks. *)
Local Definition shape i t := i = t \/ exists q ahi lo hi r al a p,
  i = old_check q ahi lo hi r al p /\ t = new_check q p lo hi r al a.
(** The block relation preserves the header and pairs each instruction with one
    instruction in the output. *)
Local Definition shaped_block b c := b_label b = b_label c /\ b_phis b = b_phis c /\
  b_jump b = b_jump c /\ Forall2 shape (b_insts b) (b_insts c).
(** The function relation retains the signature and compares the blocks in order. *)
Local Definition shaped_func f g := fn_name f = fn_name g /\ fn_linkage f = fn_linkage g /\
  fn_ret f = fn_ret g /\ fn_params f = fn_params g /\ Forall2 shaped_block (fn_blocks f) (fn_blocks g).
(** Only function bodies can change during renewal. *)
Local Definition shaped_item i t := match i,t with IFunc f,IFunc g => shaped_func f g | _,_ => i=t end.
(** The module relation pairs the input and output items in program order. *)
Local Definition shaped_module := Forall2 shaped_item.
(** An instruction definition follows the instruction relation. Parameters and phi
    definitions keep their values. *)
Local Definition shaped_def d e := match d,e with DInst i,DInst t => shape i t | _,_ => d=e end.

(** Each certificate implies the structural relation on its instructions. *)
Local Lemma to_shape dist f g doms l j i t : output_edit dist f g doms l j i t -> shape i t.
Proof.
  intros [E|(q & _ & o & p & lo & hi & r & al & a & -> & O & -> & _)].
  - now left.
  - right. destruct o; try discriminate; injection O as -> -> -> ->.
    + now exists q,None,lo,hi,r,al,a,p.
    + now exists q,(Some ahi),lo,hi,r,al,a,p.
Qed.

(** A relation that holds at each index of equal-length lists also holds pairwise
    over those lists. *)
Local Lemma pair_nth {X Y} (rel : X -> Y -> Prop) xs ys : length xs = length ys ->
  (forall n x y, nth_error xs n = Some x -> nth_error ys n = Some y -> rel x y) -> Forall2 rel xs ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros [|y ys] Len H; try discriminate; constructor.
  - exact (H 0%nat _ _ eq_refl eq_refl).
  - apply IH; [now injection Len|]. intro n; apply (H (S n)).
Qed.

(** The validator's interval map is the one attached to the function's own edit
    certificates. *)
Local Lemma edits_for dist f doms : block_intervals (fn_blocks f) = Some doms ->
  function_pair (output_edit dist f (renew_checks_func dist f) doms) f (renew_checks_func dist f).
Proof.
  intro D. destruct (function_edits dist f) as [E|(d & D' & J & P0)].
  - rewrite E. repeat split; apply identity_layout; intros; now left.
  - assert (d=doms) as -> by congruence. exact P0.
Qed.

(** The function keeps its signature and block structure through both passes. *)
Local Lemma func_shape dist f : shaped_func f (renew_checks_func dist f).
Proof.
  destruct (function_edits dist f) as [->|(d & D & Sj & N & L & R & P0 & Bs)].
  - repeat split. apply HalfCheckProof.Forall2_refl. intro b. repeat split.
    apply HalfCheckProof.Forall2_refl; intros; now left.
  - repeat split; auto. clear D. induction Bs as [|b c bs cs (Lb & Ph & J & Len & Points) _ IH]; constructor; auto.
    repeat split; auto. apply pair_nth; auto. intros n i t Ni Nt; apply (to_shape dist f _ d _ _ _ _ (Points n i t Ni Nt)).
Qed.

(** The module pass applies the function transformation in item order. *)
Local Lemma module_shape dist md : shaped_module md (renew_checks_module dist md).
Proof.
  induction md as [|it md IH]; constructor; auto. destruct it; try reflexivity. apply func_shape.
Qed.

Local Ltac split_shape H :=
  destruct H as [<- | (? & [?|] & ? & ? & ? & ? & [? ?|? ? ? ?] & ? & -> & ->)].
Local Ltac same_observation := intros; repeat match goal with
  | a : authorization |- _ => destruct a
  | h : option Z |- _ => destruct h
  end; reflexivity.
(** The global name of each item survives the pass. *)
Local Lemma refines_defined_name : forall it0 it1,
  shaped_item it0 it1 -> Validate.defined_name it1 = Validate.defined_name it0.
Proof.
  intros it0 it1 H. destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
    try (inversion H; reflexivity).
  destruct H as (Hn & _). rewrite Hn. reflexivity.
Qed.

(** The validator sees the same names in the same order when it checks for
    duplicate definitions. *)
Local Lemma refines_unique_names : forall md0 md1,
  shaped_module md0 md1 -> unique_names md1 = unique_names md0.
Proof.
  intros md0 md1 H. unfold unique_names.
  assert (Hf : forall acc,
            fold_left (fun acc it =>
                         let* seen := acc in
                         match Validate.defined_name it with
                         | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
                         | None => Some seen
                         end) md1 acc =
            fold_left (fun acc it =>
                         let* seen := acc in
                         match Validate.defined_name it with
                         | Some n => if nm_mem n seen then None else Some (nm_add n tt seen)
                         | None => Some seen
                         end) md0 acc).
  { induction H as [|it0 it1 r0 r1 Hit Hrest IH]; intros acc; simpl; [reflexivity|].
    rewrite (refines_defined_name _ _ Hit). apply IH. }
  rewrite Hf. reflexivity.
Qed.

(** A search gives the same answer when its test treats an old check and its
    replacement alike. *)
Local Lemma refines_inst_existsb : forall (p : inst -> bool) is0 is1,
  (forall q ahi lo hi r al a v,
     p (new_check q v lo hi r al a) = p (old_check q ahi lo hi r al v)) ->
  Forall2 shape is0 is1 ->
  existsb p is1 = existsb p is0.
Proof.
  intros p is0 is1 Hp H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hp].
Qed.

(** A universal instruction test is invariant when its answer agrees on each
    changed pair. *)
Local Lemma refines_inst_forallb : forall (p : inst -> bool) is0 is1,
  (forall q ahi lo hi r al a v,
     p (new_check q v lo hi r al a) = p (old_check q ahi lo hi r al v)) ->
  Forall2 shape is0 is1 ->
  forallb p is1 = forallb p is0.
Proof.
  intros p is0 is1 Hp H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hp].
Qed.

(** A scan collects the same entries when each changed instruction contributes the
    same list. *)
Local Lemma refines_inst_flat_map {X : Type} : forall (g : inst -> list X) is0 is1,
  (forall q ahi lo hi r al a v,
     g (new_check q v lo hi r al a) = g (old_check q ahi lo hi r al v)) ->
  Forall2 shape is0 is1 ->
  flat_map g is1 = flat_map g is0.
Proof.
  intros g is0 is1 Hg H. induction H as [|i0 i1 r0 r1 Hi Hr IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; [reflexivity | apply Hg].
Qed.

(** Corresponding blocks have the same labels. *)
Local Lemma refines_blocks_labels : forall bs0 bs1,
  Forall2 shaped_block bs0 bs1 -> map b_label bs1 = map b_label bs0.
Proof.
  intros bs0 bs1 H. induction H as [|b0 b1 r0 r1 (Hl & _) _ IH]; simpl; congruence.
Qed.
(** Renewal preserves every instruction that marks a function as variadic. *)
Local Lemma refines_variadic_func : forall f0 f1,
  shaped_func f0 f1 -> variadic_func f1 = variadic_func f0.
Proof.
  intros f0 f1 (_ & _ & Hr & _ & Hbs). unfold variadic_func. rewrite <- Hr. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_existsb; [|exact His]. same_observation.
Qed.

(** Renewal preserves the instructions that identify a function that calls setjmp. *)
Local Lemma refines_setjmp_func : forall f0 f1,
  shaped_func f0 f1 -> setjmp_func f1 = setjmp_func f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold setjmp_func.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_existsb; [|exact His]. same_observation.
Qed.

(** Extended floating-point values cross the same function and block boundaries
    after renewal. *)
Local Lemma refines_extended_crosses : forall f0 f1,
  shaped_func f0 f1 -> extended_crosses f1 = extended_crosses f0.
Proof.
  intros f0 f1 (_ & _ & Hr & Hps & Hbs). unfold extended_crosses.
  rewrite Hr, Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_existsb; [|exact His]. same_observation.
Qed.

(** The pass keeps the parameters, phi nodes, and calls that the validator
    inspects for proof-class definitions. *)
Local Lemma refines_proof_class_defs : forall f0 f1,
  shaped_func f0 f1 -> proof_class_defs f1 = proof_class_defs f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold proof_class_defs.
  rewrite Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_forallb; [|exact His]. same_observation.
Qed.

(** Each cycle retains the same poll edges. *)
Local Lemma refines_polls_every_cycle : forall f0 f1,
  shaped_func f0 f1 -> polls_every_cycle f1 = polls_every_cycle f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold polls_every_cycle.
  assert (Hg : map (fun b => (b_label b, map edge_label (filter (fun t => negb (is_poll t))
                                                                (jump_targets (b_jump b))))) (fn_blocks f1) =
               map (fun b => (b_label b, map edge_label (filter (fun t => negb (is_poll t))
                                                                (jump_targets (b_jump b))))) (fn_blocks f0)).
  { induction Hbs as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; congruence. }
  rewrite Hg. reflexivity.
Qed.

(** The function declares the same local objects after renewal. *)
Local Lemma refines_local_objects : forall f0 f1,
  shaped_func f0 f1 -> local_objects f1 = local_objects f0.
Proof.
  intros f0 f1 (_ & _ & _ & _ & Hbs). unfold local_objects.
  induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. eapply refines_inst_flat_map; [|exact His]. same_observation.
Qed.

(** Local allocations and local checks keep their original positions, so
    declaration order still satisfies the validator. *)
Local Lemma refines_valid_locals : forall f0 f1,
  shaped_func f0 f1 -> valid_locals f1 = valid_locals f0.
Proof.
  intros f0 f1 Hf.
  pose proof (refines_local_objects _ _ Hf) as Hlo.
  pose proof (refines_setjmp_func _ _ Hf) as Hsj.
  destruct Hf as (_ & _ & _ & _ & Hbs).
  unfold valid_locals. rewrite Hlo, Hsj.
  destruct Hbs as [|e0 e1 r0 r1 He Hr]; [reflexivity|].
  pose proof (Forall2_cons _ _ He Hr) as Hall.
  destruct He as (Hel & _ & _ & Heis).
  assert (Hdecl : forall acc,
            fold_left (fun (acc : list (name * Z) * Z) (i : inst) =>
                         let (ds, j) := acc in
                         match i with
                         | LocalAlloc x _ => (ds ++ [(x, j)], j + 1)
                         | _ => (ds, j + 1)
                         end) (b_insts e1) acc =
            fold_left (fun (acc : list (name * Z) * Z) (i : inst) =>
                         let (ds, j) := acc in
                         match i with
                         | LocalAlloc x _ => (ds ++ [(x, j)], j + 1)
                         | _ => (ds, j + 1)
                         end) (b_insts e0) acc).
  { induction Heis as [|i0 i1 xs ys Hi _ IH]; intros [ds j]; simpl; [reflexivity|].
    destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; try apply IH; destruct bd, q1; apply IH. }
  rewrite Hdecl, <- Hel. f_equal. f_equal.
  induction Hall as [|b0 b1 bs0 bs1 (Hl & _ & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite IH. f_equal.
  assert (Hchk : forall acc,
            fold_left (fun (acc : bool * Z) (i : inst) =>
                         let (ok, j) := acc in
                         (ok && match i with
                                | Let _ _ (CheckLocal x _ _ _ _) _ =>
                                    match lookup x (fst (fold_left (fun (acc0 : list (name * Z) * Z) (i0 : inst) =>
                                                                      let (ds, j0) := acc0 in
                                                                      match i0 with
                                                                      | LocalAlloc x0 _ => (ds ++ [(x0, j0)], j0 + 1)
                                                                      | _ => (ds, j0 + 1)
                                                                      end) (b_insts e0) ([], 0))) with
                                    | Some at_ => negb (name_eqb (b_label b1) (b_label e0)) || (at_ <? j)
                                    | None => false
                                    end
                                | _ => true
                                end, j + 1)) (b_insts b1) acc =
            fold_left (fun (acc : bool * Z) (i : inst) =>
                         let (ok, j) := acc in
                         (ok && match i with
                                | Let _ _ (CheckLocal x _ _ _ _) _ =>
                                    match lookup x (fst (fold_left (fun (acc0 : list (name * Z) * Z) (i0 : inst) =>
                                                                      let (ds, j0) := acc0 in
                                                                      match i0 with
                                                                      | LocalAlloc x0 _ => (ds ++ [(x0, j0)], j0 + 1)
                                                                      | _ => (ds, j0 + 1)
                                                                      end) (b_insts e0) ([], 0))) with
                                    | Some at_ => negb (name_eqb (b_label b0) (b_label e0)) || (at_ <? j)
                                    | None => false
                                    end
                                | _ => true
                                end, j + 1)) (b_insts b0) acc).
  { rewrite Hl. induction His as [|i0 i1 xs ys Hi _ IHi]; intros [ok j]; simpl; [reflexivity|].
    destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; try apply IHi; destruct bd, q1; apply IHi. }
  rewrite Hchk. reflexivity.
Qed.

(** Every instruction defines the same temporary at the same class as before. *)
Local Lemma refines_temp_defs : forall f0 f1,
  shaped_func f0 f1 -> temp_defs f1 = temp_defs f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold temp_defs.
  rewrite Hps. f_equal.
  induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [reflexivity|].
  rewrite Hph, IH. f_equal. f_equal.
  eapply refines_inst_flat_map; [|exact His]. same_observation.
Qed.

(** A temporary definition keeps its original block and index. *)
Local Lemma refines_temp_sites : forall f0 f1,
  shaped_func f0 f1 -> temp_sites f1 = temp_sites f0.
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold temp_sites.
  rewrite Hps.
  set (add := fun (m : nmap (list site)) (n : name) (s : site) =>
                nm_add n (s :: match nm_find n m with Some ss => ss | None => [] end) m).
  assert (Hf : forall m,
            fold_left (fun m b =>
                         let m1 := fold_left (fun m ph => match ph with Phi d _ _ => add m d (SAt (b_label b) (-1)) end)
                                             (b_phis b) m in
                         fst (fold_left (fun (acc : nmap (list site) * Z) ins =>
                                           let (m, j) := acc in
                                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b) j))
                                                      (inst_temp_defs ins) m, j + 1))
                                        (b_insts b) (m1, 0))) (fn_blocks f1) m =
            fold_left (fun m b =>
                         let m1 := fold_left (fun m ph => match ph with Phi d _ _ => add m d (SAt (b_label b) (-1)) end)
                                             (b_phis b) m in
                         fst (fold_left (fun (acc : nmap (list site) * Z) ins =>
                                           let (m, j) := acc in
                                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b) j))
                                                      (inst_temp_defs ins) m, j + 1))
                                        (b_insts b) (m1, 0))) (fn_blocks f0) m).
  { induction Hbs as [|b0 b1 r0 r1 (Hl & Hph & _ & His) _ IH]; intros m; simpl; [reflexivity|].
    rewrite <- Hl, Hph.
    assert (Hi : forall acc,
              fold_left (fun (acc : nmap (list site) * Z) ins =>
                           let (m, j) := acc in
                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b0) j))
                                      (inst_temp_defs ins) m, j + 1)) (b_insts b1) acc =
              fold_left (fun (acc : nmap (list site) * Z) ins =>
                           let (m, j) := acc in
                           (fold_left (fun m dk => add m (fst dk) (SAt (b_label b0) j))
                                      (inst_temp_defs ins) m, j + 1)) (b_insts b0) acc).
    { induction His as [|i0 i1 xs ys Hii _ IHi]; intros [m' j]; simpl; [reflexivity|].
      destruct Hii as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)]; try apply IHi; destruct bd, q1; apply IHi. }
    rewrite Hi. apply IH. }
  apply Hf.
Qed.

(** Each incoming edge retains its origin and poll status. *)
Local Lemma refines_incoming : forall bs0 bs1 l,
  Forall2 shaped_block bs0 bs1 -> incoming bs1 l = incoming bs0 l.
Proof.
  intros bs0 bs1 l H. unfold incoming. f_equal.
  induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite Hl, Hj, IH. reflexivity.
Qed.

(** The predecessor list depends only on block labels and jumps. *)
Local Lemma refines_preds_of : forall bs0 bs1 l,
  Forall2 shaped_block bs0 bs1 -> preds_of bs1 l = preds_of bs0 l.
Proof.
  intros bs0 bs1 l H. unfold preds_of.
  induction H as [|b0 b1 r0 r1 (Hl & _ & Hj & _) _ IH]; simpl; [reflexivity|].
  rewrite <- Hj. destruct (mem l (succ_labels (b_jump b0))); simpl; congruence.
Qed.

(** Direct calls and initializer references see the same declarations after
    renewal. The module also keeps its checked-stage classification. *)
Local Lemma refines_module_queries : forall md0 md1,
  shaped_module md0 md1 ->
  (forall n, func_sig n md1 = func_sig n md0) /\
  (forall s, init_entry_named md1 s = init_entry_named md0 s) /\
  (forall g, first_func_linkage g md1 = first_func_linkage g md0) /\
  (forall g, first_data_linkage g md1 = first_data_linkage g md0) /\
  module_checked md1 = module_checked md0.
Proof.
  intros md0 md1 H.
  repeat split.
  - apply func_sig_ext. intros n. induction H as [|it0 it1 r0 r1 Hit _ [IH A]]; simpl; [auto|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try (inversion Hit; subst; rewrite IH, A; split; reflexivity).
    pose proof (refines_variadic_func f0 f1 Hit) as Hv.
    destruct Hit as (Hn & Hlk & Hr & Hps & _).
    rewrite Hn, Hlk, Hr, Hps, Hv, IH, A. split; reflexivity.
  - intros s. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit; try (inversion Hit; subst; rewrite ?IH; reflexivity); exact IH.
  - intros g. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit; try (inversion Hit; subst; rewrite ?IH; reflexivity).
    destruct Hit as (Hn & Hlk & _). rewrite Hn, Hlk, IH. reflexivity.
  - intros g. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit; try (inversion Hit; subst; rewrite ?IH; reflexivity); exact IH.
  - unfold module_checked. induction H as [|it0 it1 r0 r1 Hit _ IH]; simpl; [reflexivity|].
    rewrite IH. f_equal.
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try (inversion Hit; reflexivity).
    destruct Hit as (_ & _ & _ & _ & Hbs).
    induction Hbs as [|b0 b1 xs ys (_ & _ & Hj & His) _ IHb]; simpl; [reflexivity|].
    rewrite Hj, IHb. f_equal. f_equal.
    eapply refines_inst_existsb; [|exact His]. same_observation.
Qed.

(** The module keeps the linkage of each function and data object. *)
Local Lemma refines_local_global : forall md0 md1 g,
  shaped_module md0 md1 -> local_global md1 g = local_global md0 g.
Proof.
  intros md0 md1 g H. destruct (refines_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
  unfold local_global. rewrite Hf, Hd. reflexivity.
Qed.

(** Static initializers refer to the same globals after the pass. *)
Local Lemma refines_valid_data : forall md0 md1 n lk al its,
  shaped_module md0 md1 -> valid_data md1 n lk al its = valid_data md0 n lk al its.
Proof.
  intros md0 md1 n lk al its H.
  destruct (refines_module_queries _ _ H) as (_ & Hi & Hf & _ & _).
  unfold valid_data, data_names_ok, func_named.
  f_equal. f_equal.
  - destruct lk; try reflexivity.
    + destruct its as [|[| |f0| |] [|]]; try reflexivity. rewrite Hf. reflexivity.
    + rewrite (refines_local_global _ _ n H). reflexivity.
  - induction its as [|it rest IH]; simpl; [reflexivity|].
    destruct it; simpl; rewrite ?Hi, IH; reflexivity.
Qed.

(** An alias retains its target, its linkage, and the direct calls that constrain
    its validity. *)
Local Lemma refines_valid_alias : forall md0 md1 n lk tg,
  shaped_module md0 md1 -> valid_alias md1 n lk tg = valid_alias md0 n lk tg.
Proof.
  intros md0 md1 n lk tg H.
  destruct (refines_module_queries _ _ H) as (_ & _ & Hf & Hd & _).
  unfold valid_alias, func_named, data_named. rewrite !Hf, !Hd.
  assert (Hff : forall seen,
            existsb (fun it => match item_name it with
                               | Some g => negb (name_eqb g n) && calls_global it n
                               | None => false
                               end) (first_funcs seen md1) =
            existsb (fun it => match item_name it with
                               | Some g => negb (name_eqb g n) && calls_global it n
                               | None => false
                               end) (first_funcs seen md0)).
  { clear Hf Hd. induction H as [|it0 it1 r0 r1 Hit _ IH]; intros seen; simpl; [reflexivity|].
    destruct it0 as [f0 | | |], it1 as [f1 | | |]; simpl in *;
      try discriminate Hit;
      try (inversion Hit; subst; try (destruct (mem _ seen)); simpl; rewrite ?IH; reflexivity).
    destruct Hit as (Hn & _ & _ & _ & Hbs). rewrite <- Hn.
    destruct (mem (fn_name f0) seen); [apply IH|].
    simpl. rewrite <- Hn, IH. f_equal. f_equal.
    induction Hbs as [|b0 b1 xs ys (_ & _ & _ & His) _ IHb]; simpl; [reflexivity|].
    rewrite IHb. f_equal. eapply refines_inst_existsb; [|exact His]. same_observation. }
  rewrite Hff. reflexivity.
Qed.
(** Corresponding entries in the definition lists have equal keys and structurally
    related definitions. *)
Local Lemma refines_all_defs : forall f0 f1,
  shaped_func f0 f1 ->
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y))
          (all_defs f0) (all_defs f1).
Proof.
  intros f0 f1 (_ & _ & _ & Hps & Hbs). unfold all_defs.
  rewrite <- Hps. apply Forall2_app.
  - apply HalfCheckProof.Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
  - induction Hbs as [|b0 b1 r0 r1 (_ & Hph & _ & His) _ IH]; simpl; [constructor|].
    apply Forall2_app; [|exact IH].
    rewrite <- Hph. apply Forall2_app.
    + apply HalfCheckProof.Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
    + induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [constructor|].
      apply Forall2_app; [|exact IHi].
      pose proof Hi as Original. destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & v & -> & ->)].
      * apply HalfCheckProof.Forall2_refl. intros [k d]. split; [reflexivity | destruct d; try reflexivity; left; reflexivity].
      * destruct bd, q1; cbn [old_check new_check inst_temp_defs flat_map map app fst]; (constructor; [split; [reflexivity | exact Original] | constructor]).
Qed.

(** Filtering for unique keys retains the same positions in both definition lists. *)
Local Lemma refines_single_definitions : forall f0 f1,
  shaped_func f0 f1 ->
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y))
          (single_definitions f0) (single_definitions f1).
Proof.
  intros f0 f1 Hf.
  pose proof (refines_all_defs _ _ Hf) as Hall.
  assert (Hkeys : map fst (all_defs f0) = map fst (all_defs f1)).
  { clear -Hall. induction Hall as [|x y xs ys [Hxy _] _ IH]; simpl; congruence. }
  unfold single_definitions.
  assert (Hfilt : forall l0 l1,
            Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) l0 l1 ->
            Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y))
                    (filter (fun d => (length (filter (fun d' => name_eqb (fst d) (fst d')) (all_defs f0)) =? 1)%nat) l0)
                    (filter (fun d => (length (filter (fun d' => name_eqb (fst d) (fst d')) (all_defs f1)) =? 1)%nat) l1)).
  { induction 1 as [|x y xs ys [Hxy Hd] _ IH]; simpl; [constructor|].
    rewrite Hxy, (HalfCheckProof.key_count_eq _ _ (fst y) Hkeys).
    destruct (length (filter (fun d' => name_eqb (fst y) (fst d')) (all_defs f0)) =? 1)%nat;
      [constructor; [split; auto | exact IH] | exact IH]. }
  apply Hfilt. exact Hall.
Qed.

(** Looking up a unique name returns related definitions in the two tables. *)
Local Lemma refines_lookup_once : forall once0 once1 n,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  match lookup n once0, lookup n once1 with
  | None, None => True
  | Some d0, Some d1 => shaped_def d0 d1
  | _, _ => False
  end.
Proof.
  intros once0 once1 n H. induction H as [|[k0 d0] [k1 d1] r0 r1 [Hk Hd] _ IH]; simpl in *; [exact I|].
  rewrite <- Hk. destruct (name_eqb n k0); [exact Hd | exact IH].
Qed.

(** Each name has a single definition in the output exactly when it has one in the
    input. *)
Local Lemma refines_once_has : forall once0 once1 n,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  once_has once1 n = once_has once0 n.
Proof.
  intros once0 once1 n H. pose proof (refines_lookup_once _ _ n H) as Hl.
  unfold once_has. destruct (lookup n once0), (lookup n once1); try contradiction; reflexivity.
Qed.
(** The integer range evaluator follows the same operands and produces the same
    memo entries. *)
Local Lemma refines_oi : forall once0 once1,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  forall fuel v k depth m, oi once1 fuel v k depth m = oi once0 fuel v k depth m.
Proof.
  intros once0 once1 Honce. induction fuel as [|f IH]; intros v k depth m; simpl.
  - destruct v; reflexivity.
  - destruct v as [n | c | g]; [|reflexivity | reflexivity].
    destruct (memo_lookup n k m); [reflexivity|].
    destruct (depth <? 32); [|reflexivity].
    pose proof (refines_lookup_once _ _ n Honce) as Hl.
    destruct (lookup n once0) as [d0|], (lookup n once1) as [d1|]; try contradiction; [|reflexivity].
    destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
    destruct Hl as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
    + destruct i0 as [n' k' o args | | | | | | | | | | ]; [|reflexivity..].
      destruct (name_eqb n' n && class_eqb k' k); [|reflexivity].
      rewrite (HalfCheckProof.op_interval_ext _ _ o args k m (fun v0 k0 m0 => IH v0 k0 (depth + 1) m0)).
      reflexivity.
    + destruct bd, q1; cbn [old_check new_check]; destruct (name_eqb q n && class_eqb A k); reflexivity.
Qed.

(** Operand ranges agree when the evaluator starts with an empty memo table. *)
Local Lemma refines_offset_interval : forall once0 once1 v k,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  offset_interval once1 v k = offset_interval once0 v k.
Proof.
  intros once0 once1 v k Honce. unfold offset_interval. rewrite (refines_oi _ _ Honce). reflexivity.
Qed.

(** The guard-chain walker follows the same pointer flights and accumulates the
    same bounds. *)
Local Lemma refines_guard_chain_go : forall once0 once1,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  forall fuel p lo hi, guard_chain_go once1 fuel p lo hi = guard_chain_go once0 fuel p lo hi.
Proof.
  intros once0 once1 Honce. induction fuel as [|f IH]; intros p lo hi; simpl; [reflexivity|].
  destruct p as [x | c | g]; [|reflexivity | reflexivity]. f_equal.
  pose proof (refines_lookup_once _ _ x Honce) as Hl.
  destruct (lookup x once0) as [d0|], (lookup x once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|destruct bd, q1; reflexivity].
  destruct i0 as [| d o args lw | | | | | | | | | ]; try reflexivity.
  destruct lw as [|b]; [reflexivity|].
  destruct (flight_term o args b) as [[ov sg]|]; [|reflexivity].
  rewrite (refines_offset_interval _ _ ov L Honce).
  destruct (offset_interval once0 ov L) as [[olo ohi]|]; [|reflexivity].
  destruct (sg =? 1); apply IH.
Qed.

(** The computed chain contains the same base pointers and offset intervals after
    renewal. *)
Local Lemma refines_guard_chain : forall once0 once1 p,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  guard_chain once1 p = guard_chain once0 p.
Proof.
  intros once0 once1 p Honce. unfold guard_chain. apply refines_guard_chain_go; exact Honce.
Qed.

(** The distance computation finds the same first common base in both pointer
    chains. *)
Local Lemma refines_pointer_distance : forall once0 once1 p p1,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  pointer_distance once1 p p1 = pointer_distance once0 p p1.
Proof.
  intros once0 once1 p p1 Honce. unfold pointer_distance.
  rewrite !(refines_guard_chain _ _ _ Honce).
  assert (Hext : forall xs,
            first_some (fun e => match exact_base once1 e with
                                 | Some (n, k) =>
                                     first_some (fun e1 => match e1 with
                                                           | (Tmp n1, (k1, k1')) =>
                                                               if name_eqb n1 n && (k1 =? k1') then Some (k - k1) else None
                                                           | _ => None
                                                           end) (guard_chain once0 p1)
                                 | None => None
                                 end) xs =
            first_some (fun e => match exact_base once0 e with
                                 | Some (n, k) =>
                                     first_some (fun e1 => match e1 with
                                                           | (Tmp n1, (k1, k1')) =>
                                                               if name_eqb n1 n && (k1 =? k1') then Some (k - k1) else None
                                                           | _ => None
                                                           end) (guard_chain once0 p1)
                                 | None => None
                                 end) xs).
  { induction xs as [|e xs IH]; cbn [first_some]; [reflexivity|].
    assert (Heb : exact_base once1 e = exact_base once0 e).
    { unfold exact_base. destruct e as [[n|c|g] [k k']]; try reflexivity.
      rewrite (refines_once_has _ _ n Honce). reflexivity. }
    rewrite Heb, IH. reflexivity. }
  apply Hext.
Qed.

Local Ltac fast_refl :=
  cbn; match goal with |- ?x = ?x => reflexivity end.

(** Range guards cover the same accesses after the pass. *)
Local Lemma refines_guard_covers : forall once0 once1 p g lo hi,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  guard_covers once1 p g lo hi = guard_covers once0 p g lo hi.
Proof.
  intros once0 once1 p g lo hi Honce. unfold guard_covers.
  destruct g as [gn | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ gn Honce) as Hl.
  destruct (lookup gn once0) as [d0|], (lookup gn once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|destruct bd, q1; reflexivity].
  destruct i0 as [| | | | | | | | | |]; try fast_refl.
  destruct o; try fast_refl. destruct args as [|v [|]]; try fast_refl.
  destruct v as [n0 | |]; try fast_refl.
  rewrite (refines_once_has _ _ n0 Honce), (refines_guard_chain _ _ p Honce). reflexivity.
Qed.

(** The lower-bound search follows the same capability donors. *)
Local Lemma refines_lower_chain : forall once0 once1 fuel p b,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  lower_chain once1 fuel p b = lower_chain once0 fuel p b.
Proof.
  intros once0 once1 fuel p b Honce. revert p.
  induction fuel as [|f IH]; intros p; cbn [lower_chain]; [reflexivity|].
  destruct p as [x | |]; [|reflexivity | reflexivity].
  unfold lower_chain at 1 2. fold lower_chain.
  pose proof (refines_lookup_once _ _ x Honce) as Hl.
  destruct (lookup x once0) as [d0|], (lookup x once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|destruct bd, q1; reflexivity].
  destruct i0 as [| ? ? ? fl | | | | | | | | | ]; try fast_refl.
  destruct fl as [|d']; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Arguments lower_chain : simpl never.

(** Limit checks retain the same size and lower-bound chain. *)
Local Lemma refines_limit_covers : forall once0 once1 p u lo hi,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  limit_covers once1 p u lo hi = limit_covers once0 p u lo hi.
Proof.
  intros once0 once1 p u lo hi Honce. unfold limit_covers.
  destruct u as [un | |]; [|reflexivity | reflexivity].
  pose proof (refines_lookup_once _ _ un Honce) as Hl.
  destruct (lookup un once0) as [d0|], (lookup un once1) as [d1|]; try contradiction; [|reflexivity].
  destruct d0 as [| |i0], d1 as [| |i1]; simpl in Hl; try discriminate; [reflexivity | reflexivity |].
  destruct Hl as [<- | (q & bd & lo0 & hi0 & r & al & q1 & p0 & -> & ->)]; [|destruct bd, q1; reflexivity].
  destruct i0 as [un' k o args | | | | | | | | | |]; try fast_refl.
  destruct k; try fast_refl. destruct o; try fast_refl.
  destruct args as [|v [|]]; try fast_refl.
  destruct v as [n0 | |]; try fast_refl.
  rewrite (refines_once_has _ _ n0 Honce), (refines_lower_chain _ _ 64 p (Tmp n0) Honce). reflexivity.
Qed.

Local Arguments guard_covers : simpl never.
Local Arguments limit_covers : simpl never.
Local Arguments hull_covered : simpl never.
Local Arguments hull_renewable : simpl never.
Local Opaque guard_chain pointer_distance offset_interval lower_chain guard_covers limit_covers.

(** The earlier live checks cover the same raw access offsets after renewal. *)
Local Lemma refines_hull_covered : forall once0 once1 i0 i1 q p lo al live,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  shape i0 i1 ->
  hull_covered i1 q p lo al live once1 = hull_covered i0 q p lo al live once0.
Proof.
  intros once0 once1 i0 i1 q p lo al live Honce Hri. unfold hull_covered.
  assert (Hraw : raw_access i1 = raw_access i0)
    by (split_shape Hri; reflexivity).
  rewrite Hraw. destruct (raw_access i0) as [[[[q' x] off] need]|]; [|reflexivity].
  destruct (access_size_align x) as [size aa].
  replace (flat_map (fun f : fact =>
                       match pointer_distance once1 (f_p f) p with
                       | Some d =>
                           if near_offset d && near_offset (f_lo f + d) && near_offset (f_hi f + d)
                           then [(f_lo f + d, f_hi f + d, f_r f)] else []
                       | None => [] end) live)
     with (flat_map (fun f : fact =>
                       match pointer_distance once0 (f_p f) p with
                       | Some d =>
                           if near_offset d && near_offset (f_lo f + d) && near_offset (f_hi f + d)
                           then [(f_lo f + d, f_hi f + d, f_r f)] else []
                       | None => [] end) live).
  - reflexivity.
  - apply HalfCheckProof.flat_map_ext. intros fa. rewrite (refines_pointer_distance _ _ (f_p fa) p Honce). reflexivity.
Qed.

(** Given the same source entries, the validator accepts the same hulls with
    either single-definition table. *)
Local Lemma refines_hull_renewable : forall renews once0 once1 p lo hi al ql qh,
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) once0 once1 ->
  hull_renewable renews once1 p lo hi al ql qh =
  hull_renewable renews once0 p lo hi al ql qh.
Proof.
  intros renews once0 once1 p lo hi al ql qh Honce. unfold hull_renewable.
  destruct ql as [nl| |], qh as [nh| |]; try fast_refl.
  destruct (lookup nl renews) as [[[[pl lol] ?] all]|]; try fast_refl.
  destruct (lookup nh renews) as [[[[ph loh] hih] alh]|]; try fast_refl.
  rewrite !(refines_pointer_distance _ _ p _ Honce). reflexivity.
Qed.


(** Looking up the two selected sources supplies the ranges and alignments used in
    the hull calculation. *)
Local Lemma hull_lookup_ok renews once p lo hi al sl sh dl dh :
  lookup (rs_q sl) renews = Some (rs_p sl,rs_lo sl,rs_hi sl,rs_al sl) ->
  lookup (rs_q sh) renews = Some (rs_p sh,rs_lo sh,rs_hi sh,rs_al sh) ->
  pointer_distance once p (Tmp (rs_p sl)) = Some dl ->
  pointer_distance once p (Tmp (rs_p sh)) = Some dh ->
  hull_span lo hi al dl dh sl sh = true ->
  hull_renewable renews once p lo hi al (Tmp (rs_q sl)) (Tmp (rs_q sh)) = true.
Proof.
  intros L H Pl Ph Span. unfold hull_renewable. now rewrite L,H,Pl,Ph.
Qed.

Local Opaque hull_covered hull_renewable.

(** ## Scheduled checks and source tables

    The backward analysis can drop the name of a scheduled check that
    renewal replaces. Every scheduled check still present in the output
    sees the same future accesses and keeps its original justification. *)

(** The two single-definition tables relate entries in order and retain their
    keys. *)
Local Definition tables := Forall2 (fun x y : name * def => fst x = fst y /\ shaped_def (snd x) (snd y)).

(** Each proof still protects the same pointer, even where renewal added proof
    operands. *)
Local Lemma proof_pointers_same f0 f1 : shaped_func f0 f1 ->
  proof_pointers f1 (single_definitions f1) = proof_pointers f0 (single_definitions f0).
Proof.
  intro H. pose proof (refines_single_definitions _ _ H) as Honce.
  destruct H as (_ & _ & _ & _ & Hbs).
    unfold proof_pointers.
      induction Hbs as [|b0 b1 r0 r1 (_ & _ & _ & His) _ IH]; simpl; [reflexivity|].
      rewrite IH. f_equal.
      induction His as [|i0 i1 xs ys Hi _ IHi]; simpl; [reflexivity|].
      rewrite IHi. f_equal.
      destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
      - destruct i0 as [q k o args | | | | | | | | | |]; try reflexivity.
        destruct k; try reflexivity. destruct (proof_pointer o args); [|reflexivity].
        rewrite (refines_once_has _ _ q Honce). reflexivity.
      - destruct bd,q1; cbn [new_check old_check proof_pointer]; rewrite (refines_once_has _ _ q Honce); reflexivity.
Qed.

(** The backward analysis sees the same access needs on both sides of each
    instruction. *)
Local Lemma ahead_step_same once0 once1 ptrs i0 i1 after : tables once0 once1 -> shape i0 i1 ->
  ahead_step once1 ptrs i1 after = ahead_step once0 ptrs i0 after.
Proof.
  intros Honce Hi.
        destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)].
          - unfold ahead_step. destruct (ahead_transparent i0); [|reflexivity].
            destruct (raw_access i0) as [[[[q x] off] r']|]; [|reflexivity].
            destruct (lookup q ptrs) as [p|]; [|reflexivity].
            rewrite (refines_guard_chain _ _ p Honce).
            assert (Hrn : forall es fs0,
                      fold_left (raise_need once1 off (fst (access_size_align x))) es fs0 =
                      fold_left (raise_need once0 off (fst (access_size_align x))) es fs0).
            { induction es as [|e es IHe]; intros fs0; simpl; [reflexivity|].
              unfold raise_need, exact_base. destruct e as [[n|c|g] [k0 k1]]; try apply IHe.
              rewrite (refines_once_has _ _ n Honce). apply IHe. }
            apply Hrn.
          - destruct bd,q1; reflexivity.
Qed.

(** An unchanged scheduled check receives the same verdict from the two definition
    tables at the same future needs. *)
Local Lemma accepts_same once0 once1 next i0 : tables once0 once1 ->
  ahead_accepts once1 next i0 = ahead_accepts once0 next i0.
Proof.
  intro Honce.
          unfold ahead_accepts. destruct i0 as [q k o args | | | | | | | | | |]; try fast_refl.
          destruct k; try fast_refl. destruct o; try fast_refl.
          destruct args as [|p [|]]; try fast_refl.
          rewrite (refines_once_has _ _ q Honce), (refines_guard_chain _ _ p Honce).
          erewrite HalfCheckProof.existsb_ext; [reflexivity|]. intros e.
          unfold exact_base. destruct e as [[n|c|g] [k0 k1]]; try reflexivity.
          rewrite (refines_once_has _ _ n Honce). reflexivity.
Qed.

(** Local getter calls keep both their positions and their links to earlier calls. *)
Local Lemma getters_same md0 md1 f0 f1 doms : shaped_module md0 md1 -> shaped_func f0 f1 ->
  repeated_getters md1 f1 doms (single_definitions f1) = repeated_getters md0 f0 doms (single_definitions f0).
Proof.
  intros Hmd Hf. pose proof (refines_single_definitions _ _ Hf) as Honce.
  destruct Hf as (_ & _ & _ & _ & Hbs).
  unfold repeated_getters.
    assert (Hsites :
              flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md1 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f1) =
              flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md0 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f0)).
    { induction Hbs as [|b0 b1 r0 r1 (Hl & _ & _ & His) _ IH]; simpl; [reflexivity|].
      rewrite IH. f_equal. f_equal. rewrite <- Hl.
      assert (Hfi : forall acc,
                fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                             let (j, ss) := acc in
                             (j + 1, match i with
                                     | Let d P Copy [Global g] =>
                                         if local_global md1 g then ss ++ [(b_label b0, j, d, g)] else ss
                                     | _ => ss
                                     end)) (b_insts b1) acc =
                fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                             let (j, ss) := acc in
                             (j + 1, match i with
                                     | Let d P Copy [Global g] =>
                                         if local_global md0 g then ss ++ [(b_label b0, j, d, g)] else ss
                                     | _ => ss
                                     end)) (b_insts b0) acc).
      { induction His as [|i0 i1 xs ys Hi _ IHi]; intros [j ss]; simpl; [reflexivity|].
        destruct Hi as [<- | (q & bd & lo & hi & r & al & q1 & p & -> & ->)]; [|destruct bd,q1; apply IHi].
        destruct i0 as [d k o args | | | | | | | | | |]; try apply IHi.
        destruct k; try apply IHi. destruct o; try apply IHi.
        destruct args as [|[| | g] [|]]; try apply IHi.
        rewrite (refines_local_global _ _ g Hmd). apply IHi. }
      apply Hfi. }
    rewrite Hsites.
    set (all_sites := flat_map (fun b =>
                          snd (fold_left (fun (acc : Z * list (name * Z * name * name)) (i : inst) =>
                                            let (j, ss) := acc in
                                            (j + 1, match i with
                                                    | Let d P Copy [Global g] =>
                                                        if local_global md0 g then ss ++ [(b_label b, j, d, g)] else ss
                                                    | _ => ss
                                                    end)) (b_insts b) (0, []))) (fn_blocks f0)).
    generalize all_sites at 2 4.
    intros xs. induction xs as [|[[[l i] d] g] rest IH]; simpl; [reflexivity|].
    rewrite (refines_once_has _ _ d Honce), IH. reflexivity.
Qed.


(** The validator finds the surviving check under its unique name with its
    original alignment as well as its bounds. *)
Local Lemma lookup_source md f doms s : setjmp_func f = false -> source_site (fn_blocks f) s ->
  once_has (single_definitions f) (rs_q s) = true -> once_has (single_definitions f) (rs_p s) = true ->
  lookup (rs_q s) (s_renews (stage_sources md f doms)) = Some (rs_p s, rs_lo s, rs_hi s, rs_al s).
Proof.
  intros Hsj (blk & n & o & r & Hblk & _ & _ & Hi1 & O) Hoq Hop.
  apply nth_error_In in Hi1. unfold source_inst in O. unfold stage_sources. rewrite Hsj.
  cbn [s_renews]. set (once := single_definitions f) in *.
  assert (Hren : renew_source once (Let (rs_q s) A o [Tmp (rs_p s)]) =
    Some (rs_q s,(rs_p s,rs_lo s,rs_hi s,rs_al s))).
  { destruct o; try discriminate; injection O as -> -> -> ->; cbn [renew_source]; now rewrite Hoq,Hop. }
  set (q1 := rs_q s) in *. set (p1 := rs_p s) in *. set (lo1 := rs_lo s) in *.
  set (hi1 := rs_hi s) in *. set (al1 := rs_al s) in *. set (args := [Tmp p1]) in *.
  set (rs := flat_map (fun b => flat_map (fun i => match renew_source once i with
                                                   | Some r => [r] | None => [] end) (b_insts b)) (fn_blocks f)).
  assert (Hin : In (q1, (p1, lo1, hi1, al1)) rs).
  { unfold rs. apply in_flat_map. exists blk. split; [exact Hblk|].
    apply in_flat_map. exists (Let q1 A o args). split; [exact Hi1|].
    rewrite Hren. left. reflexivity. }
  assert (Huniq : forall v, In (q1, v) rs -> v = (p1, lo1, hi1, al1)).
  { intros v Hv. unfold rs in Hv.
    apply in_flat_map in Hv as [b2 [Hb2 Hv]].
    apply in_flat_map in Hv as [i2 [Hi2 Hv]].
    destruct (renew_source once i2) as [[q2 v2]|] eqn:Er2; [|contradiction].
    destruct Hv as [Hv | []]. injection Hv as -> ->.
    destruct i2 as [q2' k2 o2 args2 | | | | | | | | | |]; try discriminate Er2.
    destruct k2; try discriminate Er2.
    assert (Hq2 : q2' = q1).
    { unfold renew_source in Er2.
      destruct (match o2, args2 with
                | Check lo2 hi2 _ al2, [Tmp p2] | CheckAhead lo2 hi2 _ al2 _, [Tmp p2]
                | RenewIf lo2 hi2 _ al2, [Tmp p2; _] | CheckLimit lo2 hi2 _ al2, [Tmp p2; _]
                | HalfCheck _ lo2 hi2 _ al2, [_; Tmp p2] => Some (p2, lo2, hi2, al2)
                | _, _ => None
                end) as [[[[p2 lo2] hi2] al2]|]; [|discriminate Er2].
      destruct (once_has once q2' && once_has once p2); [injection Er2 as -> _; reflexivity | discriminate Er2]. }
    subst q2'.
    pose proof (HalfCheckProof.once_unique_def _ _ _ _ Hoq
      (def_member _ _ _ _ _ _ Hblk Hi1) (def_member _ _ _ _ _ _ Hb2 Hi2)) as Eq.
    injection Eq as <- <-. congruence. }
  clear -Hin Huniq. induction rs as [|[k v] rest IH]; simpl in *; [contradiction|].
  destruct (name_eqb q1 k) eqn:Ek.
  - apply term_eqb_eq in Ek. subst k. f_equal. apply Huniq. left. reflexivity.
  - destruct Hin as [Heq | Hin].
    + injection Heq as <- _. rewrite term_eqb_refl in Ek. discriminate Ek.
    + apply IH; [exact Hin | intros v' Hv'; apply Huniq; right; exact Hv'].
Qed.

(** An instruction occurs in a function when one of the function's blocks contains
    it. *)
Local Definition occurs f i := exists b, In b (fn_blocks f) /\ In i (b_insts b).

(** A rewritten check cannot remove another surviving check's justification. A
    justified name has a single definition, so the two checks would have to be
    the same instruction. *)
Local Lemma push_justification f0 f1 n lo hi r al ahi p :
  shaped_func f0 f1 -> occurs f1 (Let n A (CheckAhead lo hi r al ahi) [p]) ->
  forall i t next js ks, shape i t -> occurs f1 t -> mem n ks = mem n js ->
  mem n (match ahead_accepts (single_definitions f1) next t with Some q => q::ks | None => ks end) =
  mem n (match ahead_accepts (single_definitions f0) next i with Some q => q::js | None => js end).
Proof.
  intros F (b & B & N) i t next js ks Sh (c & C & T) Acc.
  pose proof (refines_single_definitions _ _ F) as Tbl.
  destruct Sh as [<-|(q & h & l & u & rr & aa & a & v & -> & ->)].
  - rewrite (accepts_same _ _ _ _ Tbl). destruct (ahead_accepts _ _ _) as [q|]; [|exact Acc].
    change (name_eqb n q || mem n ks = name_eqb n q || mem n js). now rewrite Acc.
  - destruct h as [h|]; [|destruct a; exact Acc]. unfold old_check, ahead_accepts.
    destruct a; cbn [new_check]; destruct (once_has (single_definitions f0) q) eqn:Single; try exact Acc.
    all: cbn [andb]; destruct (existsb _ _); [|exact Acc].
    all: change (mem n ks = name_eqb n q || mem n js); rewrite Acc;
      destruct (name_eqb n q) eqn:E; [|reflexivity]; apply term_eqb_eq in E; subst q.
    all: rewrite <- (refines_once_has _ _ n Tbl) in Single;
      pose proof (HalfCheckProof.once_unique_def _ _ _ _ Single (def_member _ _ _ _ _ _ B N)
        (def_member _ _ _ _ _ _ C T)) as Bad; discriminate.
Qed.

(** The backward scan preserves membership in the justification list for each
    scheduled check that survives renewal. *)
Local Lemma ahead_kept f0 f1 n lo hi r al ahi p :
  shaped_func f0 f1 -> occurs f1 (Let n A (CheckAhead lo hi r al ahi) [p]) ->
  mem n (ahead_justified f1 (single_definitions f1)) = mem n (ahead_justified f0 (single_definitions f0)).
Proof.
  intros F Target. pose proof (refines_single_definitions _ _ F) as Tbl.
  pose proof (proof_pointers_same _ _ F) as P0.
  destruct F as (N & L & Rt & Ps & Bs).
  pose proof (HalfCheckProof.Forall2_rev _ _ _ Bs) as Rev.
  unfold ahead_justified, ahead_fold. rewrite P0, (refines_blocks_labels _ _ Bs).
  set (ptrs := proof_pointers f0 (single_definitions f0)). set (order := map b_label (fn_blocks f0)).
  set (rel := fun (s t : list (name*facts) * list name) => fst s = fst t /\ mem n (snd s) = mem n (snd t)).
  assert (Fold : forall xs ys, Forall2 shaped_block xs ys -> (forall c, In c ys -> In c (fn_blocks f1)) ->
    forall st0 st1, rel st1 st0 ->
    rel (fold_left (ahead_block order (single_definitions f1) ptrs) ys st1)
        (fold_left (ahead_block order (single_definitions f0) ptrs) xs st0)).
  { intros xs ys H. induction H as [|b c xs ys (Lab & Ph & Ju & Ins) _ IH];
      intros Sub [m js] [m' ks] [Eq Mem]; cbn [fst snd] in Eq,Mem; subst m'; [now split|].
    cbn [fold_left]. apply IH; [intros; apply Sub; now right|]. unfold ahead_block. rewrite Lab,Ph,Ju.
    assert (Walk : forall ins outs, Forall2 shape ins outs -> (forall t, In t outs -> occurs f1 t) ->
      forall after next js ks, mem n ks = mem n js ->
      let p0 := ahead_insts (single_definitions f0) ptrs ins after next js in
      let p1 := ahead_insts (single_definitions f1) ptrs outs after next ks in
      fst p1 = fst p0 /\ mem n (snd p1) = mem n (snd p0)).
    { intros ins outs R0. induction R0 as [|i t ins outs Sh _ Ind]; intros Sub0 after next u v E;
        [now split|]. cbn [ahead_insts]. rewrite (ahead_step_same _ _ _ _ _ _ Tbl Sh).
      apply Ind; [intros; apply Sub0; now right|]. eapply push_justification;
        [repeat split; eassumption|exact Target|exact Sh|apply Sub0; now left|exact E]. }
    specialize (Walk _ _ (HalfCheckProof.Forall2_rev _ _ _ Ins)
      ltac:(intros t T; exists c; split; [apply Sub; now left|apply (proj2 (in_rev _ _)); exact T])).
    match goal with |- context [ahead_insts _ _ _ ?after ?next ks] => specialize (Walk after next js ks Mem) end.
    destruct (ahead_insts _ _ _ _ _ ks), (ahead_insts _ _ _ _ _ js).
    cbn [fst snd] in Walk. destruct Walk as [-> K]. now split. }
  specialize (Fold _ _ Rev ltac:(intros c H; apply (proj2 (in_rev _ _)); exact H) ([],[]) ([],[]) ltac:(now split)).
  exact (proj2 Fold).
Qed.

(** A surviving scheduled check needs the same membership verdict from the two
    justification lists. *)
Local Definition scheduled_ok (s0 s1 : src) i :=
  match i with Let q A (CheckAhead _ _ _ _ _) [_] => mem q (s_ahead s1) = mem q (s_ahead s0) | _ => True end.

(** ## Replaying the evidence pass

    A successful validator step either consumes its instruction alone
    or consumes its following access as well. The rewritten block takes
    the same step and produces the same list of live [[evidence]] facts. *)

Local Ltac use_fallback lemma :=
  match goal with
  | H : checked_inst_rest _ ?ins _ _ = Some _ |- _ => left; exact (lemma ins H)
  end.

(** An unchanged instruction advances over corresponding tails and leaves the same
    live facts. *)
Local Lemma refines_checked_inst_rest_same : forall s0 s1 i rest0 rest1 live rest0' live',
  no_reader i = true ->
  Forall2 (fun x y => fst x = fst y /\ shaped_def (snd x) (snd y)) (s_once s0) (s_once s1) ->
  scheduled_ok s0 s1 i ->
  s_getters s1 = s_getters s0 ->
  Forall2 shape rest0 rest1 ->
  checked_inst_rest s0 i rest0 live = Some (rest0', live') ->
  (rest0' = rest0 /\ checked_inst_rest s1 i rest1 live = Some (rest1, live')) \/
  (exists a0 a1 r0 r1,
     rest0 = a0 :: r0 /\ rest1 = a1 :: r1 /\
     shape a0 a1 /\ Forall2 shape r0 r1 /\
     rest0' = r0 /\ checked_inst_rest s1 i rest1 live = Some (r1, live')).
Proof.
  intros s0 s1 i rest0 rest1 live rest0' live' NoReader Honce Hah Hget Hrest Ec.
  assert (Hafter_ref : forall i0 i1 fs, shape i0 i1 -> evidence_after i1 fs = evidence_after i0 fs)
    by (intros i0 i1 fs Sh; split_shape Sh; reflexivity).
  assert (Hpu_ref : forall i0 i1 q lo hi r al,
            shape i0 i1 -> proof_use i1 q lo hi r al = proof_use i0 q lo hi r al)
    by (intros i0 i1 q lo hi r al Sh; split_shape Sh; reflexivity).
  assert (Hraw_ref : forall i0 i1, shape i0 i1 -> raw_access i1 = raw_access i0)
    by (intros i0 i1 Sh; split_shape Sh; reflexivity).
  assert (Hat_ref : forall i0 i1, shape i0 i1 -> ahead_transparent i1 = ahead_transparent i0)
    by (intros i0 i1 Sh; split_shape Sh; reflexivity).
  assert (Hcov_ref : forall i0 i1 q lo hi r al,
            shape i0 i1 -> covered_access i1 q lo hi r al = covered_access i0 q lo hi r al)
    by (intros i0 i1 q lo hi r al Sh; split_shape Sh; reflexivity).
  assert (Hsto_ref : forall i0 i1 st,
            shape i0 i1 -> storage_effects i1 st = storage_effects i0 st)
    by (intros i0 i1 st Sh; split_shape Sh; reflexivity).
  set (permitted := fun ii =>
    match ii with
    | RawCall _ _ _ | Touch _ | Call _ (Tmp _) _
    | Let _ P (Add | Sub | Itop) _
    | Let _ P Copy [Tmp _] | Let _ P Copy [Const _] => false
    | _ => true
    end).
  set (covered := fun ii once =>
    match raw_access ii with
    | Some (q, x, _, _) =>
        reusing_access ii x &&
        match fact_of q live with
        | Some fa => covered_access ii q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) ||
                     hull_covered ii q (f_p fa) (f_lo fa) (f_al fa) live once
        | None => false
        end
    | None => permitted ii
    end).
  set (after := fun ii getters =>
    match ii with
    | Let d P Copy [Global g] =>
        match lookup d getters with
        | Some g1 => if name_eqb g1 g then kill d live else evidence_after ii live
        | None => evidence_after ii live
        end
    | _ => evidence_after ii live
    end).
  assert (Hcovered : forall ii, covered ii (s_once s1) = covered ii (s_once s0)).
  { intro ii. unfold covered. destruct (raw_access ii) as [[[[q x] off] r]|]; [|reflexivity].
    destruct (fact_of q live) as [fa|]; [|reflexivity].
    rewrite (refines_hull_covered _ _ _ _ q (f_p fa) (f_lo fa) (f_al fa) live
               Honce (or_introl eq_refl)). reflexivity. }
  assert (Hfb : forall ii,
    (if covered ii (s_once s0) then Some (rest0, after ii (s_getters s0)) else None) =
       Some (rest0', live') ->
    rest0' = rest0 /\
    (if covered ii (s_once s1) then Some (rest1, after ii (s_getters s1)) else None) =
       Some (rest1, live')).
  { intros ii H. rewrite Hcovered, Hget. destruct (covered ii (s_once s0)); [|discriminate H].
    injection H as <- <-. split; reflexivity. }
  assert (Hwa : forall ii q p lo hi r al (ok0 ok1 : bool),
            ok1 = ok0 ->
            (if negb ok0 then None else
             match rest0 with
             | access :: r0 => if proof_use access q lo hi r al
                               then Some (r0, after_check ii access q p lo hi r al live) else None
             | [] => None
             end) = Some (rest0', live') ->
            exists a0 a1 r0 r1,
              rest0 = a0 :: r0 /\ rest1 = a1 :: r1 /\
              shape a0 a1 /\ Forall2 shape r0 r1 /\
              rest0' = r0 /\
              (if negb ok1 then None else
               match rest1 with
               | access :: r1' => if proof_use access q lo hi r al
                                  then Some (r1', after_check ii access q p lo hi r al live) else None
               | [] => None
               end) = Some (r1, live')).
  { intros ii q p lo hi r al ok0 ok1 -> H.
    destruct (negb ok0); [discriminate H|].
    inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate H|].
    destruct (proof_use a0 q lo hi r al) eqn:Hpu; [|discriminate H].
    injection H as <- <-. exists a0, a1, r0, r1. repeat split; auto.
    rewrite (Hpu_ref _ _ _ _ _ _ _ Ha), Hpu.
    unfold after_check. rewrite (Hafter_ref _ _ _ Ha). reflexivity. }
  destruct i as [q k o args | | | | | | | | | |]; try (use_fallback Hfb).
  destruct k; try (use_fallback Hfb).
  - (* k = A *)
    destruct o; try discriminate NoReader; try (use_fallback Hfb).
    + (* Check *)
      destruct args as [|p [|]]; try (use_fallback Hfb).
      right. exact (Hwa _ q p lo hi r align true true eq_refl Ec).
    + (* CheckAhead *)
      destruct args as [|p [|]]; try (use_fallback Hfb).
      unfold checked_inst_rest in Ec |- *. cbn [scheduled_ok] in Hah. rewrite Hah.
      destruct (negb (mem q (s_ahead s0))); [discriminate Ec|].
      inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate Ec|].
      destruct (proof_use a0 q lo ahi r align && ahead_transparent a0) eqn:Hpa; [|discriminate Ec].
      injection Ec as <- <-. apply andb_true_iff in Hpa as [Hpu Hat].
      right. exists a0, a1, r0, r1. repeat split; auto.
      rewrite (Hpu_ref _ _ _ _ _ _ _ Ha), (Hat_ref _ _ Ha), Hpu, Hat.
      unfold after_check. rewrite (Hafter_ref _ _ _ Ha). reflexivity.
    + (* RenewIf *)
      destruct args as [|p [|g [|]]]; try (use_fallback Hfb).
      right. eapply Hwa; [exact (refines_guard_covers _ _ p g lo hi Honce) | exact Ec].
    + (* CheckLimit *)
      destruct args as [|p [|u [|]]]; try (use_fallback Hfb).
      right. eapply Hwa; [exact (refines_limit_covers _ _ p u lo hi Honce) | exact Ec].
    + (* CheckLocal *)
      destruct args; try (use_fallback Hfb).
      unfold checked_inst_rest in Ec |- *.
      inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate Ec|].
      destruct (raw_access a0) as [[[[q' acc_x] acc_off] r0']|] eqn:Era; [|discriminate Ec].
      destruct acc_off; [|discriminate Ec | discriminate Ec].
      destruct (name_eqb q' q && covered_access a0 q 0 bytes r align && storage_effects a0 Local') eqn:Hok;
        [|discriminate Ec].
      injection Ec as <- <-. right. exists a0, a1, r0, r1. repeat split; auto.
      rewrite (Hraw_ref _ _ Ha), Era, (Hcov_ref _ _ _ _ _ _ _ Ha), (Hsto_ref _ _ _ Ha), Hok.
      rewrite (Hafter_ref _ _ _ Ha). reflexivity.
  - (* k = F *)
    destruct o; try (use_fallback Hfb).
    unfold checked_inst_rest in Ec |- *.
    inversion Hrest as [|a0 a1 r0 r1 Ha Hr]; subst; [discriminate Ec|].
    destruct a0 as [| | | | | cr cl cargs | | | | | ]; try discriminate Ec.
    destruct cl as [q'| |]; try discriminate Ec.
    destruct (name_eqb q' q) eqn:Eq'; [|discriminate Ec].
    destruct Ha as [<- | (? & ? & ? & ? & ? & ? & ? & ? & Hdis & _)]; [|discriminate Hdis].
    injection Ec as <- <-. right. exists (RawCall cr (Tmp q') cargs), (RawCall cr (Tmp q') cargs), r0, r1.
    repeat split; auto. left. reflexivity.
    rewrite Eq'. reflexivity.
Qed.

(** An access that fits below an early upper bound also fits below the check's
    full upper bound. *)
Local Lemma use_larger access q lo ahi hi r al : ahi <= hi ->
  proof_use access q lo ahi r al = true -> proof_use access q lo hi r al = true.
Proof.
  intros Le. unfold proof_use. destruct access; try solve [auto|discriminate|reflexivity];
    match goal with |- context [covered_access ?i _ _ _ _ _] => generalize i end;
    intro i; unfold covered_access; destruct (raw_access i) as [[[[q' x] delta] rr]|]; try discriminate;
    destruct (access_size_align x) as [sz alignment]; rewrite !andb_true_iff;
    repeat rewrite Z.leb_le; intuition lia.
Qed.

(** The two evidence steps consume corresponding instructions and return the same
    live facts. *)
Local Definition step_result (s1 : src) (t : inst) rest0 rest1 live rest0' live' :=
  (rest0' = rest0 /\ checked_inst_rest s1 t rest1 live = Some (rest1, live')) \/
  (exists a0 a1 r0 r1, rest0 = a0::r0 /\ rest1 = a1::r1 /\
     shape a0 a1 /\ Forall2 shape r0 r1 /\ rest0' = r0 /\
     checked_inst_rest s1 t rest1 live = Some (r1, live')).

(** The evidence comparison works for any incoming facts and corresponding
    instruction tails. *)
Local Definition step_agrees (s0 s1 : src) i t :=
  forall rest0 rest1 live rest0' live', Forall2 shape rest0 rest1 ->
    checked_inst_rest s0 i rest0 live = Some (rest0',live') ->
    step_result s1 t rest0 rest1 live rest0' live'.

(** A certified renewal with a covered access satisfies the validator and installs
    the new check's live fact. *)
Local Lemma new_step dist info once s1 q p lo hi r al a access rest live :
  supports dist info once p lo hi r al a ->
  (forall s, In s (origins a) -> lookup (rs_q s) (s_renews s1) = Some (rs_p s,rs_lo s,rs_hi s,rs_al s)) ->
  tables once (s_once s1) ->
  proof_use access q lo hi r al = true ->
  let i := new_check q p lo hi r al a in
  checked_inst_rest s1 i (access::rest) live = Some (rest, after_check i access q p lo hi r al live).
Proof.
  intros Sup Source Ptr Use. destruct a as [s d|sl sh dl dh]; cbn [new_check checked_inst_rest].
  - destruct Sup as (_ & _ & P0 & Sub). rewrite (Source s (or_introl eq_refl)), (refines_pointer_distance _ _ _ _ Ptr), P0.
    unfold subsumes in Sub. repeat rewrite andb_true_iff in Sub.
    destruct Sub as (((((B0 & B1) & B2) & _) & B3) & B4).
    now rewrite B1,B2,B3,B4,Use.
  - destruct Sup as (_ & _ & _ & Pl & Ph & Span).
    assert (HullOK : hull_renewable (s_renews s1) (s_once s1) p lo hi al (Tmp (rs_q sl)) (Tmp (rs_q sh)) = true).
    { rewrite (refines_hull_renewable _ _ _ _ _ _ _ _ _ Ptr).
      eapply hull_lookup_ok; [apply Source; now left|apply Source; right; now left|exact Pl|exact Ph|exact Span]. }
    now rewrite HullOK,Use.
Qed.

(** Replacing a full or scheduled check consumes the same access and leaves the
    same facts. *)
Local Lemma changed_step dist info once s0 s1 i t q md defs :
  valid_inst md defs i = true ->
  changed dist info once (fun s => lookup (rs_q s) (s_renews s1) = Some (rs_p s,rs_lo s,rs_hi s,rs_al s)) q i t ->
  tables once (s_once s1) ->
  step_agrees s0 s1 i t.
Proof.
  intros Valid (o & p & lo & hi & r & al & a & -> & O & -> & Sup & Os) Ptr.
  intros xs ys live rest live' Shape Step. unfold step_result. right.
  assert (Src := proj1 (Forall_forall _ _) Os).
  destruct o; try discriminate; injection O as -> -> -> ->;
    cbn [checked_inst_rest] in Step;
    try (destruct (negb (mem q (s_ahead s0))); [discriminate|]);
    inversion Shape as [|ac bc as_ bs_ A0 Tail]; subst; cbn [negb] in Step; try discriminate.
  all: match type of Step with context [if ?ok then _ else _] => destruct ok eqn:Use; [|discriminate] end;
    injection Step as <- <-; exists ac,bc,as_,bs_; repeat split; auto.
  all: assert (B : proof_use bc q lo hi r al = true).
  1,3: assert (E : proof_use bc q lo hi r al = proof_use ac q lo hi r al) by (split_shape A0; reflexivity);
    rewrite E; first [exact Use | apply andb_true_iff in Use as [Use _]; apply (use_larger ac q lo ahi hi r al);
      [cbn [valid_inst valid_op] in Valid; rewrite !andb_true_iff in Valid; apply Z.lt_le_incl, Z.ltb_lt; tauto |exact Use]].
  all: rewrite (new_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sup Src Ptr B);
    unfold after_check; destruct a; split_shape A0; reflexivity.
Qed.

(** A pointwise implication lifts to a pairwise relation on instruction lists. *)
Local Lemma pair_weaken {X Y} (R S0 : X -> Y -> Prop) xs ys :
  (forall x y, R x y -> S0 x y) -> Forall2 R xs ys -> Forall2 S0 xs ys.
Proof. intros F H. induction H; constructor; auto. Qed.

(** Each block scan takes the same number of steps and returns the same exit
    facts. *)
Local Lemma replay s0 s1 fuel xs ys live out :
  Forall2 (fun i t => shape i t /\ step_agrees s0 s1 i t) xs ys ->
  checked_insts s0 fuel xs live = Some out -> checked_insts s1 fuel ys live = Some out.
Proof.
  revert xs ys live out. induction fuel as [|fuel IH]; intros xs ys live out P0 H;
    destruct P0 as [|i t xs ys [Sh Step] T]; try exact H; try discriminate.
  cbn [checked_insts] in H |- *. destruct (checked_inst_rest s0 i xs live) as [[rest fs]|] eqn:E; [|discriminate].
  destruct (Step xs ys live rest fs (pair_weaken _ _ _ _ (fun _ _ h => proj1 h) T) E) as
    [[-> Next]|(a & b & r & u & -> & -> & _ & _ & -> & Next)].
  - rewrite Next. eapply IH; eauto.
  - rewrite Next. inversion T. eapply IH; eauto.
Qed.

(** Every certified function edit satisfies the evidence comparison at its
    instruction. *)
Local Lemma point_agrees dist md0 md1 f g doms l j i t :
  shaped_module md0 md1 -> shaped_func f g -> setjmp_func f = false ->
  no_reader i = true -> valid_inst md0 (temp_defs f) i = true -> occurs g t ->
  output_edit dist f g doms l j i t ->
  step_agrees (stage_sources md0 f doms) (stage_sources md1 g doms) i t.
Proof.
  intros Modules Shape NoJ Read Valid Occ Edit.
  assert (NJ : setjmp_func g = false) by now rewrite (refines_setjmp_func _ _ Shape).
  pose proof (refines_single_definitions _ _ Shape) as Tables.
  destruct Edit as [<-|(q & _ & Change)].
  - intros xs ys live rest fs R0 E. eapply refines_checked_inst_rest_same with (1:=Read) (6:=E); auto.
    + unfold stage_sources. now rewrite NoJ,NJ.
    + destruct i as [q k o args| | | | | | | | | |]; cbn [scheduled_ok]; try easy.
      destruct k,o; try easy. destruct args as [|p [|]]; try easy.
      unfold stage_sources. rewrite NoJ,NJ. eapply ahead_kept; eassumption.
    + unfold stage_sources. rewrite NoJ,NJ. now apply getters_same.
  - eapply changed_step; [exact Valid| |].
    + eapply change_lift; [intros; eassumption| |exact Change].
      intros a p lo hi r al s E I0 ((Site & Q & P0) & Final & Dom).
      eapply lookup_source; [exact NJ|exact Final| |];
        rewrite (refines_once_has _ _ _ Tables),count_once; [rewrite Q|rewrite P0]; reflexivity.
    + unfold stage_sources. now rewrite NJ.
Qed.

(** Corresponding blocks receive the same predecessor facts and return the same
    exit facts throughout the function. *)
Local Lemma evidence_layout dist md0 md1 f g doms :
  shaped_module md0 md1 -> shaped_func f g -> setjmp_func f = false -> body_all no_reader f = true ->
  body_all (valid_inst md0 (temp_defs f)) f = true ->
  layout (output_edit dist f g doms) (fn_blocks f) (fn_blocks g) ->
  evidence_pass (stage_sources md0 f doms) f = true -> evidence_pass (stage_sources md1 g doms) g = true.
Proof.
  intros M Shape NJ Read Valid Bs V.
  destruct Shape as (N & L & R & P0 & Shapes). unfold evidence_pass in V |- *.
  match type of V with context [fold_left ?st _ _] => set (old_step := st) in V end.
  match goal with |- context [fold_left ?st _ _] => set (new_step0 := st) end.
  assert (Next : forall b c table result, In b (fn_blocks f) -> In c (fn_blocks g) ->
    block_pair (output_edit dist f g doms) b c -> old_step (Some table) b = Some result ->
    new_step0 (Some table) c = Some result).
  { intros b c table result B C (Lab & Ph & Ju & Len & Pt) E.
    unfold old_step in E. unfold new_step0. rewrite <- Lab, <- Ph, <- Len, (refines_incoming _ _ _ Shapes).
    match type of E with context [checked_insts _ _ _ ?fs] => set (live := fs) in * end.
    destruct (checked_insts _ _ _ live) as [out|] eqn:Run; [|discriminate].
    assert (Pairs : Forall2 (fun i t => shape i t /\ step_agrees (stage_sources md0 f doms)
      (stage_sources md1 g doms) i t) (b_insts b) (b_insts c)).
    { apply pair_nth; auto. intros n i t Ni Nt. specialize (Pt _ _ _ Ni Nt).
      split; [eapply to_shape; exact Pt|]. eapply point_agrees; try exact M; try exact NJ; try exact Pt.
      - repeat split; assumption.
      - exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Read b B) _ (nth_error_In _ _ Ni)).
      - exact (proj1 (forallb_forall _ _) (proj1 (forallb_forall _ _) Valid b B) _ (nth_error_In _ _ Ni)).
      - exists c. eauto using nth_error_In. }
    now rewrite (replay _ _ _ _ _ _ _ Pairs Run). }
  assert (Failure : forall xs, fold_left old_step xs None = None) by (induction xs; auto).
  assert (Fold : forall xs ys, layout (output_edit dist f g doms) xs ys ->
    (forall b, In b xs -> In b (fn_blocks f)) -> (forall c, In c ys -> In c (fn_blocks g)) ->
    forall acc result, fold_left old_step xs acc = Some result -> fold_left new_step0 ys acc = Some result).
  { intros xs ys H. induction H as [|b c xs ys Pair _ IH]; intros B C acc result E; [exact E|].
    destruct acc as [table|]; [|rewrite Failure in E; discriminate].
    cbn [fold_left] in E |- *. destruct (old_step (Some table) b) as [next|] eqn:Step;
      [|rewrite Failure in E; discriminate]. rewrite (Next _ _ _ _ (B _ (or_introl eq_refl)) (C _ (or_introl eq_refl)) Pair Step).
    eapply IH; eauto using in_cons. }
  destruct (fold_left old_step _ (Some [])) eqn:Run; [|discriminate].
  rewrite (Fold _ _ Bs ltac:(auto) ltac:(auto) _ _ Run). reflexivity.
Qed.

(** ## Typing and dominance

    Renewal adds a use of each source proof at the target check. Each
    source defines an access proof at a dominating site, so the added
    operands satisfy both the class check and the dominance check. *)

(** Each limit instruction contributes the one temporary whose uses the validator
    restricts. *)
Local Definition limit_names f :=
  flat_map (fun b => flat_map (fun i => match i with
    | Let n _ (Limit _) _ => [n] | _ => [] end) (b_insts b)) (fn_blocks f).

(** A source proof has class A, dominates the new use, and has a definition
    distinct from every limit definition. *)
Local Lemma source_static f doms l j s :
  temp_classes_ok (temp_defs f) = true ->
  known_source (build_names_info f) (fn_blocks f) s ->
  source_dominates doms (rs_label s) (rs_idx s) l j = true ->
  valid_use (temp_defs f) A (Tmp (rs_q s)) = true /\
  dominated_use (temp_sites f) doms l j (rs_q s) = true /\ mem (rs_q s) (limit_names f) = false.
Proof.
  intros Classes ((b & n & o & r & B & L & J & N & Op) & Q & P0) Dom.
  pose proof (nth_error_In _ _ N) as I0.
  split.
  - pose proof (HalfCheckProof.inst_in_temp_defs _ _ _ _ _ _ _ B I0 eq_refl) as Class.
    cbn [valid_use]. now rewrite (HalfCheckProof.temp_classes_ok_lookup _ _ _ Classes Class).
  - split.
    + destruct (HalfCheckProof.temp_sites_has_inst _ _ _ _ _ _ _ B N) as (sites & S0 & InSites).
      unfold dominated_use. rewrite S0. apply existsb_exists. eexists; split; [exact InSites|].
      unfold site_dominates. now rewrite L, <- J.
    + assert (Ho : once_has (single_definitions f) (rs_q s) = true) by (now rewrite count_once,Q).
      eapply HalfCheckProof.half_source_not_limit; [exact B|exact I0|reflexivity| |exact Ho].
      unfold source_inst in Op. destruct o; try discriminate; injection Op as -> -> -> ->; reflexivity.
Qed.

(** The validity of an unchanged instruction depends on the same signatures and
    initializer entries in both modules. *)
Local Lemma valid_same_inst : forall md0 md1 defs i, shaped_module md0 md1 ->
  valid_inst md1 defs i = valid_inst md0 defs i.
Proof.
  intros md0 md1 defs i Hmd.
  destruct (refines_module_queries _ _ Hmd) as (Hsig & Hinit & _ & _ & _).
  destruct i as [q k o args | | | | r cl args | | | | | |]; simpl; try reflexivity.
  - destruct k; try reflexivity. destruct o; try reflexivity.
    destruct args as [|[| |g] [|]]; try reflexivity. rewrite Hinit. reflexivity.
  - destruct cl as [| |g]; try reflexivity. rewrite Hinit, Hsig. reflexivity.
Qed.

(** A limit temporary can appear only as the limit operand of a limit check. *)
Local Definition limit_use limits i :=
  let none_read us := negb (existsb (fun u => mem u limits) us) in
  match i with
  | Let _ _ (CheckLimit _ _ _ _) [p; u] =>
      none_read (value_temps [p]) && match u with Tmp n => mem n limits | _ => false end
  | _ => none_read (inst_uses i) end.

(** The added proof operands preserve instruction typing, dominance, and the
    restriction on limit reads. *)
Local Lemma static_point md0 md1 dist f g doms l j i t :
  shaped_module md0 md1 -> temp_classes_ok (temp_defs f) = true ->
  output_edit dist f g doms l j i t ->
  (valid_inst md0 (temp_defs f) i = true -> valid_inst md1 (temp_defs f) t = true) /\
  (forallb (dominated_use (temp_sites f) doms l j) (inst_uses i) = true ->
   forallb (dominated_use (temp_sites f) doms l j) (inst_uses t) = true) /\
  (limit_use (limit_names f) i = true -> limit_use (limit_names f) t = true).
Proof.
  intros M Classes Edit. rewrite (valid_same_inst _ _ _ _ M).
  destruct Edit as [<-|(q & _ & o & p & lo & hi & r & al & a & -> & O & -> & Sup & Os)]; [easy|].
  assert (Good : forall s, In s (origins a) ->
    valid_use (temp_defs f) A (Tmp (rs_q s)) = true /\
    dominated_use (temp_sites f) doms l j (rs_q s) = true /\ mem (rs_q s) (limit_names f) = false).
  { intros s H. destruct (proj1 (Forall_forall _ _) Os s H) as [Src [_ Dom]].
    now apply source_static. }
  destruct o; try discriminate; injection O as -> -> -> ->; destruct a as [s d|sl sh dl dh].
  all: cbn [origins] in Good;
    first [destruct (Good _ (or_introl eq_refl)) as (V1 & D1 & L1);
           destruct (Good _ (or_intror (or_introl eq_refl))) as (V2 & D2 & L2)
          |destruct (Good _ (or_introl eq_refl)) as (V1 & D1 & L1)].
  all: cbn [new_check valid_inst op_arg_classes valid_op op_result_ok combine fst snd length
    Nat.eqb class_eqb forallb limit_use inst_uses value_temps flat_map app existsb];
    rewrite ?V1,?V2,?D1,?D2,?L1,?L2,?andb_true_r; cbn [andb orb];
    repeat rewrite andb_true_iff; tauto.
Qed.

(** Blockwise implications carry a validator test through a whole function layout. *)
Local Lemma layout_forall (R0 : point_relation) bs cs (test0 test1 : block -> bool) :
  layout R0 bs cs ->
  (forall b c, block_pair R0 b c -> test0 b = true -> test1 c = true) ->
  forallb test0 bs = true -> forallb test1 cs = true.
Proof.
  intros H F. induction H; cbn [forallb]; [easy|]. rewrite !andb_true_iff. intuition eauto.
Qed.

(** A sitewise implication carries an instruction test through a pair of blocks. *)
Local Lemma inst_forall (R0 : point_relation) b c (p q : inst -> bool) :
  block_pair R0 b c ->
  (forall n i t, R0 (b_label b) (Z.of_nat n) i t -> p i = true -> q t = true) ->
  forallb p (b_insts b) = true -> forallb q (b_insts c) = true.
Proof.
  intros (_ & _ & _ & Len & Points) F P0. apply forallb_forall. intros t H.
  apply In_nth_error in H as [n Nt]. destruct (mate_nth _ _ _ _ (eq_sym Len) Nt) as [i Ni].
  eapply F; [eapply Points; eassumption|]. exact (proj1 (forallb_forall _ _) P0 i (nth_error_In _ _ Ni)).
Qed.

(** Both bodies define exactly the same limit temporaries. *)
Local Lemma limits_same f g : shaped_func f g -> limit_names g = limit_names f.
Proof.
  intros (_ & _ & _ & _ & Bs). unfold limit_names. induction Bs as [|b c bs cs (_ & _ & _ & Ins) _ IH];
    cbn [flat_map]; [reflexivity|]. rewrite IH. f_equal.
  eapply refines_inst_flat_map; [|exact Ins]. same_observation.
Qed.

(** Each new read refers to an access proof, so the transformed function still
    obeys the restriction on limit reads. *)
Local Lemma limits_ok dist f g doms :
  shaped_func f g -> temp_classes_ok (temp_defs f) = true ->
  layout (output_edit dist f g doms) (fn_blocks f) (fn_blocks g) ->
  limit_reads f = true -> limit_reads g = true.
Proof.
  intros Shape Classes Bs. unfold limit_reads. fold (limit_names f) (limit_names g).
  rewrite (limits_same _ _ Shape). remember (limit_names f) as limits eqn:E.
  destruct limits as [|n ns]; [easy|]. fold (limit_use (n::ns)).
  apply (layout_forall _ _ _ _ _ Bs). intros b c Pair.
  pose proof Pair as Original. destruct Pair as (L & Ph & J & Len & Pt). rewrite <- Ph, <- J.
  rewrite !andb_true_iff. intros [[Ins Jump] Phis]. repeat split; auto.
  eapply inst_forall; [exact Original| |exact Ins].
  intros k i t Edit. rewrite E. exact (proj2 (proj2 (static_point [] [] _ _ _ _ _ _ _ _ (Forall2_nil _) Classes Edit))).
Qed.

(** The dominance walk checks each instruction at its own index and the jump at
    the block's final index. *)
Local Definition dom_walk sites doms l jump := fix walk (ins : list inst) (j : Z) : bool :=
  match ins with
  | [] => forallb (dominated_use sites doms l j) (jump_uses jump)
  | i::xs => forallb (dominated_use sites doms l j) (inst_uses i) && walk xs (j+1) end.

(** Corresponding walks advance their indices together and check the same jump at
    the end. *)
Local Lemma walk_ok sites doms l jump xs ys j :
  length xs = length ys ->
  (forall n i t, nth_error xs n = Some i -> nth_error ys n = Some t ->
    forallb (dominated_use sites doms l (j + Z.of_nat n)) (inst_uses i) = true ->
    forallb (dominated_use sites doms l (j + Z.of_nat n)) (inst_uses t) = true) ->
  dom_walk sites doms l jump xs j = true -> dom_walk sites doms l jump ys j = true.
Proof.
  revert ys j. induction xs as [|i xs IH]; intros [|t ys] j Len P0; try discriminate; [easy|].
  cbn [dom_walk]. rewrite !andb_true_iff. intros [H T]. split.
  - specialize (P0 0%nat _ _ eq_refl eq_refl). rewrite Z.add_0_r in P0. exact (P0 H).
  - eapply IH; [now injection Len| |exact T]. intros n x y N M.
    replace (j+1+Z.of_nat n) with (j+Z.of_nat (S n)) by lia. apply P0; assumption.
Qed.

(** Each newly introduced use has a dominating definition in the function's
    original site table. *)
Local Lemma dominance_ok dist f g doms :
  shaped_func f g -> temp_classes_ok (temp_defs f) = true ->
  layout (output_edit dist f g doms) (fn_blocks f) (fn_blocks g) ->
  definitions_dominate f doms = true -> definitions_dominate g doms = true.
Proof.
  intros Shape Classes Bs. unfold definitions_dominate. rewrite (refines_temp_sites _ _ Shape).
  assert (Ends : map (fun b => (b_label b,Z.of_nat (length (b_insts b)))) (fn_blocks g) =
                 map (fun b => (b_label b,Z.of_nat (length (b_insts b)))) (fn_blocks f)).
  { clear -Bs. induction Bs as [|b c bs cs (L & _ & _ & Len & _) _ IH]; cbn [map]; congruence. }
  rewrite Ends. apply (layout_forall _ _ _ _ _ Bs). intros b c (L & Ph & J & Len & Pt).
  rewrite <- L, <- Ph, <- J. destruct (negb (is_reachable doms (b_label b))); [easy|].
  rewrite !andb_true_iff. intros [Ins Phi]. split; [|exact Phi].
  apply (walk_ok (temp_sites f) doms (b_label b) (b_jump b) (b_insts b) (b_insts c) 0 Len); [|exact Ins].
  intros n i t N T. rewrite Z.add_0_l.
  exact (proj1 (proj2 (static_point [] [] _ _ _ _ _ _ _ _ (Forall2_nil _) Classes (Pt _ _ _ N T)))).
Qed.

(** The validator accepts the new instructions alongside the original jump and phi
    nodes. *)
Local Lemma blocks_ok dist md0 md1 f g doms :
  shaped_module md0 md1 -> shaped_func f g -> temp_classes_ok (temp_defs f) = true ->
  layout (output_edit dist f g doms) (fn_blocks f) (fn_blocks g) ->
  forallb (valid_block md0 f (temp_defs f)) (fn_blocks f) = true ->
  forallb (valid_block md1 g (temp_defs f)) (fn_blocks g) = true.
Proof.
  intros M (_ & _ & Ret & _ & Shapes) Classes Bs. apply (layout_forall _ _ _ _ _ Bs).
  intros b c Pair. pose proof Pair as (L & Ph & J & Len & Pt).
  unfold valid_block, valid_jump, labels. rewrite <- L, <- Ph, <- J, <- Ret,
    (refines_blocks_labels _ _ Shapes), (refines_preds_of _ _ _ Shapes).
  rewrite !andb_true_iff. intros [[[P0 Ins] Ju] K]. repeat split; auto.
  eapply inst_forall; [exact Pair| |exact Ins]. intros n i t E.
  exact (proj1 (static_point _ _ _ _ _ _ _ _ _ _ M Classes E)).
Qed.

(** Validating each block establishes validity of every instruction in its body. *)
Local Lemma valid_body md f :
  forallb (valid_block md f (temp_defs f)) (fn_blocks f) = true ->
  body_all (valid_inst md (temp_defs f)) f = true.
Proof.
  intro H. apply forallb_forall. intros b B. apply (proj1 (forallb_forall _ _) H) in B.
  unfold valid_block in B. rewrite !andb_true_iff in B. tauto.
Qed.

(** The function retains its structural, typing, dominance, and evidence checks
    inside the renewed module. *)
Local Lemma renew_valid_func dist md f :
  valid_func md f = true -> body_all no_reader f = true ->
  valid_func (renew_checks_module dist md) (renew_checks_func dist f) = true.
Proof.
  intros V Read. set (g := renew_checks_func dist f). fold g. set (md1 := renew_checks_module dist md). fold md1.
  pose proof (func_shape dist f) as Shape. fold g in Shape.
  pose proof (module_shape dist md) as M. fold md1 in M.
  pose proof Shape as (_ & Link & Ret & _ & Shapes).
  destruct (refines_module_queries _ _ M) as (_ & _ & _ & _ & Checked).
  assert (Edges : forall l, existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks g) =
                           existsb (fun b => mem l (succ_labels (b_jump b))) (fn_blocks f)).
  { clear -Shapes. intro l. induction Shapes as [|b c bs cs (_ & _ & J & _) _ IH]; cbn [existsb]; congruence. }
  pose proof (refines_blocks_labels _ _ Shapes) as Labels.
  unfold valid_func in V |- *. rewrite (refines_temp_defs _ _ Shape), (refines_extended_crosses _ _ Shape),
    (refines_proof_class_defs _ _ Shape), (refines_valid_locals _ _ Shape), <- Link, <- Ret, Checked, Labels.
  destruct (fn_blocks f) as [|b bs] eqn:B; [discriminate|].
  destruct (fn_blocks g) as [|c cs] eqn:C; [discriminate Labels|]. injection Labels as Lab _.
  rewrite Edges, Lab. destruct (block_intervals (b::bs)) as [doms|] eqn:D; [|discriminate].
  assert (Intervals : block_intervals (fn_blocks f) = Some doms) by now rewrite B.
  destruct (edits_for dist f doms Intervals) as (_ & _ & _ & _ & Bs). fold g in Bs.
  pose proof (layout_intervals _ _ _ Bs) as DI. rewrite B,C,D in DI. rewrite <- DI.
  rewrite !andb_true_iff in V |- *. destruct V as [[[[[[[[[[[SSA VL] VR] VX] VD] Classes] VE] VP] Dom] Locals] Blocks] Stage].
  repeat split; try assumption.
  - eapply dominance_ok; eassumption.
  - rewrite <- B in Blocks. rewrite <- C. eapply blocks_ok; eassumption.
  - apply orb_true_iff in Stage as [U|Stage]; apply orb_true_iff; [now left|right].
    unfold stage_func in Stage |- *. rewrite !andb_true_iff in Stage |- *.
    destruct Stage as [[Ev Lim] Poll]. split; [split|].
    + destruct (setjmp_func f) eqn:Sj.
      * assert (E : g = f) by (unfold g, renew_checks_func; now rewrite Sj).
        subst g. rewrite E. unfold stage_sources in Ev |- *. rewrite Sj in Ev |- *. exact Ev.
      * eapply evidence_layout; try eassumption. apply valid_body. now rewrite B.
    + eapply limits_ok; eassumption.
    + now rewrite (refines_polls_every_cycle _ _ Shape).
Qed.

(** A valid input module remains valid when it enters renewal without
    instructions that read an earlier check as a renewal source. *)
Theorem renew_checks_preserves_valid : forall dist md, Validate.valid md = Some true ->
  no_renew_readers_module md = true -> Validate.valid (renew_checks_module dist md) = Some true.
Proof.
  intros dist md V Readers. unfold Validate.valid in V |- *.
  assert (Outside : existsb (fun it => match it with IOutside _ _ => true | _ => false end)
    (renew_checks_module dist md) = existsb (fun it => match it with IOutside _ _ => true | _ => false end) md).
  { clear V Readers. unfold renew_checks_module. induction md as [|it md IH]; [reflexivity|].
    cbn [map existsb]. rewrite IH. now destruct it. }
  rewrite Outside. destruct (existsb _ md); [discriminate|]. injection V as V. f_equal.
  unfold valid_items in V |- *. pose proof (module_shape dist md) as M.
  apply andb_true_iff in V as [Unique Valid]. apply andb_true_iff. split; [now rewrite (refines_unique_names _ _ M)|].
  apply forallb_forall. intros t T. apply in_map_iff in T as (it & <- & I0).
  apply (proj1 (forallb_forall _ _) Valid) in I0 as V. apply (proj1 (forallb_forall _ _) Readers) in I0 as R.
  destruct it; cbn [renew_checks_item]; [now apply renew_valid_func|reflexivity| |].
  - now rewrite (refines_valid_data _ _ _ _ _ _ M).
  - now rewrite (refines_valid_alias _ _ _ _ _ M).
Qed.

(** ## Runtime soundness

    The validator's soundness theorem applies once renewal has preserved
    validity. Pizlonation supplies a valid input to renewal, and the same
    argument applies when reuse precedes renewal and half checks follow it. *)

Module CheckRenewSound (R : Runtime).
  Module PS := PizlonateSound R.

  (** A runtime that satisfies the Fil-C interface can execute a renewed
      valid module without reaching an [[unchecked]] outcome. *)
  Theorem valid_renew_checks_no_unchecked : forall dist md ge f xs fr m fuel s0 c s w,
    Validate.valid md = Some true -> no_renew_readers_module md = true ->
    ge_module ge = renew_checks_module dist md -> ge_free ge = R.free ->
    In (IFunc f) (renew_checks_module dist md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros dist md ge f xs fr m fuel s0 c s w V Readers.
    exact (PS.valid_module_no_unchecked ge _ f xs fr m fuel s0 c s w
      (renew_checks_preserves_valid dist md V Readers)).
  Qed.

  (** Renewal applies to the checks that pizlonation emits for a valid
      unchecked module. *)
  Theorem pizlonate_renew_checks_no_unchecked : forall dist m_in m_out md ge f xs fr m fuel s0 c s w,
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = renew_checks_module dist md -> ge_free ge = R.free ->
    In (IFunc f) (renew_checks_module dist md) -> call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros dist m_in m_out md ge f xs fr m fuel s0 c s w Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as (out & Decode & V).
    rewrite Dec in Decode. injection Decode as <-.
    apply (valid_renew_checks_no_unchecked dist md); [exact V|].
    apply unstaged_implies_no_renew_readers. eapply PizlonateProof.pizlonate_module_unstaged_checks; eauto.
  Qed.

  (** Reuse preserves the instruction restriction that renewal needs.
      Half checks preserve the validity of the renewed module in turn. *)
  Theorem pizlonate_combined_no_unchecked : forall mode dist m_in m_out md ge f xs fr m fuel s0 c s w,
    let md' := HalfCheck.half_checks_module (renew_checks_module dist (reuse_checks_module mode md)) in
    PizlonateEvidenceProof.valid_unchecked_module m_in ->
    Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
    ge_module ge = md' -> ge_free ge = R.free -> In (IFunc f) md' ->
    call_frame f xs = Some fr -> R.ready s0 m ->
    PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
    step ge c <> Done (Unchecked w).
  Proof.
    intros mode dist m_in m_out md ge f xs fr m fuel s0 c s w md' Input Run Dec.
    destruct (PizlonateProof.pizlonate_module_valid _ _ Input Run) as (out & Decode & V).
    rewrite Dec in Decode. injection Decode as <-. apply (PS.valid_module_no_unchecked ge md').
    apply HalfCheckProof.half_checks_preserves_valid, renew_checks_preserves_valid.
    - apply CheckReuseProof.reuse_checks_preserves_valid; [exact V|].
      exact (PizlonateProof.pizlonate_module_fresh_checks _ _ _ Input Run Dec).
    - apply unstaged_implies_no_renew_readers, reuse_checks_preserves_unstaged.
      exact (PizlonateProof.pizlonate_module_unstaged_checks _ _ _ Input Run Dec).
  Qed.
End CheckRenewSound.

(** The interpreter supplies a concrete runtime for all three soundness results. *)
Module InterpCheckRenewSound := CheckRenewSound InterpRuntime.

(** Interpreting a valid module after renewal preserves its runtime safety. *)
Corollary interp_renew_checks_no_unchecked : forall dist md globals f xs fr m fuel s0 c s w,
  let md' := renew_checks_module dist md in
  let ge := mkGenv md' globals InterpRuntime.free in
  Validate.valid md = Some true -> no_renew_readers_module md = true ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckRenewSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros dist md globals f xs fr m fuel s0 c s w md' ge V Readers.
  exact (InterpCheckRenewSound.valid_renew_checks_no_unchecked dist md ge f xs fr m fuel s0 c s w
    V Readers eq_refl eq_refl).
Qed.

(** The interpreter can run a pizlonated module after renewal. *)
Corollary interp_pizlonate_renew_checks_no_unchecked : forall dist m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := renew_checks_module dist md in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckRenewSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros dist m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpCheckRenewSound.pizlonate_renew_checks_no_unchecked dist m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** The interpreter can also run the output of all three check optimizations. *)
Corollary interp_pizlonate_combined_no_unchecked : forall mode dist m_in m_out md globals f xs fr m fuel s0 c s w,
  let md' := HalfCheck.half_checks_module (renew_checks_module dist (reuse_checks_module mode md)) in
  let ge := mkGenv md' globals InterpRuntime.free in
  PizlonateEvidenceProof.valid_unchecked_module m_in ->
  Pizlonate.pizlonate_module m_in = Some m_out -> Transport.decode_module m_out = Some md ->
  In (IFunc f) md' -> call_frame f xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckRenewSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros mode dist m_in m_out md globals f xs fr m fuel s0 c s w md' ge Input Run Dec.
  exact (InterpCheckRenewSound.pizlonate_combined_no_unchecked mode dist m_in m_out md ge f xs fr m fuel s0 c s w
    Input Run Dec eq_refl eq_refl).
Qed.

(** ## Interpreter examples

    Each example checks memory again after a call has cleared the live
    facts. The examples use the same pointer, a pointer at a constant
    displacement, and an access between two checked spans. *)

(** The same-pointer example renews the first check after the call. *)
Example example_renew_zero_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_renew_zero_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_renew_zero_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckRenewSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  apply (InterpCheckRenewSound.valid_renew_checks_no_unchecked RNZero [IFunc example_renew_zero_input]
    ge example_renew_zero_output xs fr m fuel s0 c s w);
    first [vm_compute; reflexivity | left; reflexivity].
Qed.

(** The displaced pointer stays within the span of the earlier check. *)
Example example_renew_any_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_renew_any_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_renew_any_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckRenewSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  apply (InterpCheckRenewSound.valid_renew_checks_no_unchecked RNAny [IFunc example_renew_any_input]
    ge example_renew_any_output xs fr m fuel s0 c s w);
    first [vm_compute; reflexivity | left; reflexivity].
Qed.

(** The two outer checks justify the access between them. *)
Example example_renew_hull_no_unchecked : forall globals xs fr m fuel s0 c s w,
  let md := [IFunc example_renew_hull_output] in
  let ge := mkGenv md globals InterpRuntime.free in
  call_frame example_renew_hull_output xs = Some fr -> InterpRuntime.ready s0 m ->
  InterpCheckRenewSound.PS.S.GD.G.H.P.I.RM.mreachable ge (mkConfig fr [] m fuel, s0) (c,s) ->
  step ge c <> Done (Unchecked w).
Proof.
  intros globals xs fr m fuel s0 c s w md ge.
  apply (InterpCheckRenewSound.valid_renew_checks_no_unchecked RNHull [IFunc example_renew_hull_input]
    ge example_renew_hull_output xs fr m fuel s0 c s w);
    first [vm_compute; reflexivity | left; reflexivity].
Qed.
