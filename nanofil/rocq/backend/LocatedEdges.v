(** A [[phi]] reads one value on each incoming edge. The allocator
    numbers both ends of the edge and the temporary it reads. We
    show that the numbered lookup selects the same operand, even
    when the other incoming values are constants. *)

From Stdlib Require Import List Bool Lia ZArith.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate Walk Single.
From Backend Require Import Asm Plan Abi Layout Regs RegsProof Amd64Survives
  Amd64AllocatedState Amd64AllocatedClasses Amd64AllocatedCollision Amd64EmitAllocation
  Amd64EmitEdges Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts.
Import ListNotations.
Local Open Scope list_scope.

Definition injective_numbers (m : nmap nat) :=
  forall x y i, nm_find x m = Some i -> nm_find y m = Some i -> x = y.

Lemma label_numbers pl : injective_numbers (block_numbers pl).
Proof.
  unfold block_numbers. enough (forall bs i m, injective_numbers m ->
      (forall x j, nm_find x m = Some j -> (j < i)%nat) ->
      injective_numbers (number_eblocks_labels bs i m)) as Step.
  { apply Step; unfold injective_numbers; intros; rewrite nm_find_empty in *; discriminate. }
  induction bs as [|b bs IH]; intros i m Inj Bound; [exact Inj|].
  cbn [number_eblocks_labels]. destruct (nm_mem _ _); apply IH; try exact Inj.
  - intros. eapply Nat.lt_lt_succ_r. eauto.
  - intros x y j X Y. rewrite nm_find_add in X,Y.
    destruct (name_eqb x _) eqn:A, (name_eqb y _) eqn:B.
    + apply term_eqb_eq in A,B. congruence.
    + injection X as <-. specialize (Bound _ _ Y). lia.
    + injection Y as <-. specialize (Bound _ _ X). lia.
    + eauto.
  - intros x j X. rewrite nm_find_add in X. destruct (name_eqb _ _).
    + injection X as <-. lia.
    + specialize (Bound _ _ X). lia.
Qed.

Lemma temporary_numbers f pl tm rm : assignment f pl tm rm ->
  injective_numbers tm /\ forall n k, In (n,k) (function_temps f) -> exists t, nm_find n tm = Some t.
Proof.
  intros (cm & names & count & N & _). unfold numbering in N. split.
  - pose proof (function_numbered f) as F. rewrite N in F. destruct F as [_ [_ [Index _]]].
    intros n d t A B. apply Index in A,B. congruence.
  - intros n k D. pose proof (numbered_definition f n k D) as F. rewrite N in F.
    destruct F as (t & c & T & _). eauto.
Qed.

Lemma phi_lookup tm bm pairs p i n t : injective_numbers bm ->
  nm_find p bm = Some i -> nm_find n tm = Some t -> lookup p pairs = Some (Tmp n) ->
  lookup_phi_edge_src i (phi_pairs_to_r_acc tm bm pairs []) = Some t.
Proof.
  intros Inj P N. enough (forall acc, lookup p pairs = Some (Tmp n) ->
    exists tail, phi_pairs_to_r_acc tm bm pairs acc = rev acc ++ tail /\
                 lookup_phi_edge_src i tail = Some t) as Aux.
  { intro H. destruct (Aux [] H) as (tail & -> & E). exact E. }
  induction pairs as [|[q v] ps IH]; intros acc H; [discriminate|].
  cbn [lookup] in H. cbn [phi_pairs_to_r_acc]. destruct (name_eqb p q) eqn:Eq.
  - apply term_eqb_eq in Eq. subst q. injection H as ->. rewrite P,N.
    enough (forall xs acc, exists tail, phi_pairs_to_r_acc tm bm xs acc = rev acc ++ tail) as App.
    { destruct (App ps ((i,Some t) :: acc)) as (tail & ->).
      cbn [rev]. rewrite <- app_assoc. eexists. split; [reflexivity|].
      cbn [app lookup_phi_edge_src]. now rewrite (proj2 (nat_eqb_spec i i) eq_refl). }
    clear acc IH. induction xs as [|[a b] xs Rec]; intros acc.
    + exists []. cbn [phi_pairs_to_r_acc]. unfold rev'. now rewrite <- rev_alt, app_nil_r.
    + cbn [phi_pairs_to_r_acc]. destruct (nm_find a bm) as [j|]; [|apply Rec].
      destruct (Rec ((j,match b with Tmp x => nm_find x tm | _ => None end)::acc)) as (tail & ->).
      cbn [rev]. rewrite <- app_assoc. eauto.
  - destruct (nm_find q bm) as [j|] eqn:Q; [|now apply IH].
    destruct (IH ((j,match v with Tmp x => nm_find x tm | _ => None end)::acc) H) as (tail & -> & E).
    cbn [rev]. rewrite <- app_assoc. eexists. split; [reflexivity|]. cbn [app lookup_phi_edge_src].
    destruct (nat_eqb j i) eqn:J; [|exact E]. apply nat_eqb_spec in J. subst j.
    rewrite (Inj _ _ _ P Q), term_eqb_refl in Eq. discriminate.
Qed.

Lemma numbered_phis tm bm phis acc u ps :
  In (u,ps) (phis_to_r_acc tm bm phis acc) <-> In (u,ps) acc \/
    exists d k pairs, In (Phi d k pairs) phis /\ nm_find d tm = Some u /\
      ps = phi_pairs_to_r_acc tm bm pairs [].
Proof.
  revert acc. induction phis as [|[x c vs] phis IH]; intros acc.
  - cbn [phis_to_r_acc]. unfold rev'. rewrite <- rev_alt, <- in_rev.
    split; [auto|intros [H|(? & ? & ? & [] & _)]; exact H].
  - cbn [phis_to_r_acc]. destruct (nm_find x tm) as [t|] eqn:E; rewrite IH; cbn [In].
    + split.
      * intros [[A|A]|(d & k & pairs & I & N & P)]; [|auto|right; eauto 8].
        injection A as <- <-. right. eauto 8.
      * intros [A|(d & k & pairs & [A|A] & N & P)]; [auto| |right; eauto 8].
        injection A as <- <- <-. left. left. congruence.
    + split.
      * intros [A|(d & k & pairs & I & N & P)]; [auto|right; eauto 8].
      * intros [A|(d & k & pairs & [A|A] & N & P)]; [auto| |right; eauto 8].
        injection A as <- <- <-. congruence.
Qed.

Definition phi_set rm rb := rblock_phi_defs_acc (Some (rm_dom_map rm)) (rb_phis rb) [].

Lemma phi_member tm bm rm rb b n t : injective_numbers tm ->
  rb_phis rb = phis_to_r_acc tm bm (b_phis b) [] ->
  nm_find n tm = Some t -> zmap_find_nat t rm <> None ->
  (In t (phi_set rm rb) <-> In n (map phi_name (b_phis b))).
Proof.
  intros Inj Ph N R. unfold phi_set. rewrite Ph, (proj2 (rblock_phi_defs_spec _ _ _) t).
  split.
  - intros [[]|[Def _]]. apply in_map_iff in Def as ([u ps] & E & I). simpl in E. subst u.
    apply numbered_phis in I as [[]|(d & k & pairs & I & D & _)].
    rewrite (Inj _ _ _ N D). apply in_map_iff. exists (Phi d k pairs). auto.
  - intro Def. apply in_map_iff in Def as ([d k pairs] & E & I). simpl in E. subst d.
    right. split.
    + apply in_map_iff. exists (t,phi_pairs_to_r_acc tm bm pairs []). split; [reflexivity|].
      apply numbered_phis. right. eauto 8.
    + apply filter_keep_dom_iff. split; [now left|exact R].
Qed.

Lemma numbered_source f pl tm rm rb b p i d k pairs n t : assignment f pl tm rm ->
  In b (fn_blocks f) -> rb_phis rb = phis_to_r_acc tm (block_numbers pl) (b_phis b) [] ->
  In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
  nm_find p (block_numbers pl) = Some i -> nm_find n tm = Some t -> zmap_find_nat t rm <> None ->
  In t (rblock_phi_edge_uses_acc (Some (rm_dom_map rm)) i (rb_phis rb) []).
Proof.
  intros A B Ph I H P N R. rewrite Ph. apply (proj2 (rblock_phi_edge_uses_spec _ _ _ _) t). right.
  assert (K : In (d,k) (function_temps f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. left. apply in_map_iff. exists (Phi d k pairs). auto. }
  destruct (proj2 (temporary_numbers _ _ _ _ A) _ _ K) as (u & U).
  exists u,(phi_pairs_to_r_acc tm (block_numbers pl) pairs []). split.
  - apply numbered_phis. right. eauto 8.
  - split; [exact (phi_lookup _ _ _ _ _ _ _ (label_numbers pl) P N H)|].
    apply filter_keep_dom_iff. split; [now left|exact R].
Qed.

(** ## Finding a numbered block

    The allocator numbers blocks in their original order. We keep
    the full list of phi inputs when we recover a block by label. *)

Record indexed pl tm eb rb : Prop := {
  member : In rb (numbered_blocks pl tm);
  label_index : nm_find (eb_label eb) (block_numbers pl) = Some (rb_idx rb);
  body_index : rb_insts rb = map (number_site tm) (eb_insts eb);
  phis_index : rb_phis rb = phis_to_r_acc tm (block_numbers pl) (eb_phis eb) [];
  jump_index : rb_jump_uses rb = names_to_tids tm (ejump_uses (eb_jump eb));
  targets_index : rb_succs rb = targets_to_succs_acc (block_numbers pl) (ejump_targets (eb_jump eb)) []
}.

Lemma index_block pl tm eb : no_dups (map eb_label (allocated_blocks pl)) = true ->
  In eb (allocated_blocks pl) -> exists rb, indexed pl tm eb rb.
Proof.
  intros Unique Here. destruct (In_nth_error _ _ Here) as (pos & At).
  pose proof (number_at _ O nm_empty _ _ Unique At (nm_find_empty _ _)) as Label.
  change (nm_find (eb_label eb) (block_numbers pl) = Some pos) in Label.
  set (make := fun i => mkRBlock i
    (targets_to_succs_acc (block_numbers pl) (ejump_targets (eb_jump eb)) [])
    (phis_to_r_acc tm (block_numbers pl) (eb_phis eb) [])
    (einsts_to_r_acc tm (eb_insts eb) []) (names_to_tids tm (ejump_uses (eb_jump eb)))).
  exists (make pos). constructor; try reflexivity; [|exact Label|].
  - unfold numbered_blocks. rewrite eblocks_to_r_acc_eq. cbn [rev app].
    fold (block_numbers pl). clear Label Unique Here. rewrite <- (Nat.add_0_l pos).
    generalize O. revert pos At. generalize (allocated_blocks pl) as bs.
    induction bs as [|x xs IH]; intros [|j] H i; try discriminate H.
    + injection H as E. subst x. left. now rewrite Nat.add_0_r.
    + right. rewrite Nat.add_succ_r. exact (IH _ H (S i)).
  - unfold make. cbn [rb_insts]. now rewrite Amd64AllocatedAfter.number_list.
Qed.
