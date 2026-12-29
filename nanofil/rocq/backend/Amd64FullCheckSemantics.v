(** A [[renew|renewal]] can trust a previously proved range.
    The AMD64 backend checks that range again at the current
    address. We compare these instructions in the IR semantics,
    including the pointer they bind and the trap they report.

    The [[validator]] rules out [[unchecked]] outcomes on
    reachable executions. Here we only need this property of the
    particular instruction we replace. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Ops Runtime Semantics Maps Cfg Validate.
From Backend Require Import Plan Fuse Abi Amd64FullCheck.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The reason for a trap

    A renewal reports a failed access to a freed object as
    out of bounds. A full check reports the same reason because
    deallocation reduces the object's extent to zero. *)

Local Lemma freed_access m p a n r al b reg :
  freed_empty (m_regions m) -> 0 < n ->
  (ptr_cap p = Obj b \/ ptr_cap p = Ro b) ->
  object_region b (m_regions m) = Some reg -> r_life reg = Freed ->
  access_res m a (ptr_cap p) n r al = Some (RTrap OutOfBounds).
Proof.
  intros Empty Positive Cap Found FreedNow.
  pose proof (Empty _ _ Found FreedNow) as End.
  assert (Miss : (addr b <=? a) && (a + n <=? r_end reg) = false).
  { apply andb_false_iff. rewrite !Z.leb_gt. lia. }
  destruct Cap as [->| ->]; unfold access_res, cap_access_res; now rewrite Found, Miss.
Qed.

Lemma renew_as_check m p a n r al chk out :
  freed_empty (m_regions m) -> 0 < n ->
  access_res m a (ptr_cap p) n r al = Some chk ->
  renew_res chk p m = Some out ->
  (forall why, out <> RUnchecked why) ->
  checked_res chk (WPtr p) = out.
Proof.
  intros Empty Positive Access Renew Safe.
  destruct chk as [u|why|why]; try (now injection Renew as <-).
  destruct why; try (now injection Renew as <-).
  all: cbn [renew_res] in Renew;
    destruct (ptr_cap p) eqn:Cap in Renew;
    try (injection Renew as <-; exfalso; exact (Safe Span eq_refl)).
  all: destruct (object_region _ _) as [reg|] eqn:Found in Renew; [|discriminate].
  all: destruct (r_life reg) eqn:Life in Renew; injection Renew as <-.
  all: try (exfalso; exact (Safe Span eq_refl)).
  all: try reflexivity.
  all: pose proof (freed_access m p a n r al _ _ Empty Positive
        ltac:(first [left; exact Cap|right; exact Cap]) Found Life) as Trap; congruence.
Qed.

(** ## The step at a renewal

    Replacing the instruction keeps the environment, memory
    and outcome, even on a failed check. We handle scheduled
    checks separately because they can defer a trap. *)

Definition scheduled (i : inst) :=
  match i with Let _ A (CheckAhead _ _ _ _ _) _ => true | _ => false end.

Theorem full_check_step ge fr m i out md classes :
  freed_empty (m_regions m) -> valid_inst md classes i = true ->
  scheduled i = false ->
  inst_step ge fr m i = Some out ->
  (forall why, out <> IStop (Unchecked why)) ->
  inst_step ge fr m (prepared_check i) = Some out.
Proof.
  intros Empty Valid Ordinary Run Safe.
  destruct (prepared_cases i) as [->|(q & lo & hi & r & al & args & -> & Kind)];
    [exact Run|].
  assert (Size : 0 < hi - lo).
  { destruct Kind; try discriminate Ordinary; cbn [valid_inst valid_op] in Valid;
      unfold check_ok in Valid;
      repeat rewrite andb_true_iff in Valid; rewrite Z.ltb_lt in Valid; lia. }
  destruct Kind; try discriminate Ordinary.
  all: cbn [inst_step op_arg_classes map2_option] in Run |- *.
  all: repeat match type of Run with
       | context [value_x ?g ?e ?k ?v] =>
           destruct (value_x g e k v) as [[]|]; try discriminate Run
       end.
  all: cbn [op_res op_res_int] in Run |- *.
  all: try (injection Run as <-; exfalso; eapply Safe; reflexivity).
  all: match type of Run with context [if ?c then _ else _] => destruct c end.
  all: try exact Run.
  all: try (injection Run as <-; exfalso; eapply Safe; reflexivity).
  all: destruct (access_res _ _ _ _ _ _) as [chk|] eqn:Access; [|discriminate].
  all: cbn beta iota in Run |- *.
  3: destruct chk as [|[]|]; try exact Run.
  all: destruct (renew_res _ _ _) as [rr|] eqn:Renew; [|discriminate].
  all: rewrite (renew_as_check _ _ _ _ _ _ _ _ Empty Size Access Renew); [exact Run|].
  all: intros why Eq; subst rr; injection Run as <-; exact (Safe why eq_refl).
Qed.

(** ## Captured bounds with no remaining reads

    A [[span_test]] returns an integer, so we must keep it
    if another instruction needs that result. The use table
    counts reads in jumps and phi nodes across the whole
    function, including blocks the current path skips. *)

Inductive captured (d : name) : finst -> Prop :=
| CapturedSpan p lo hi : captured d (FPlain (Let d W (SpanTest lo hi) [p]))
| CapturedLimit p size : captured d (FPlain (Let d L (Limit size) [p])).

Local Lemma reads_set (m : nmap unit) d ns :
  nm_mem d (fold_left (fun m n => nm_add n tt m) ns m) = true <->
  nm_mem d m = true \/ In d ns.
Proof.
  revert m. induction ns as [|a ns IH]; intros m.
  - cbn [fold_left In]. tauto.
  - cbn [fold_left In]. rewrite IH, nm_mem_add, orb_true_iff.
    destruct (name_eqb d a) eqn:Same.
    + apply term_eqb_eq in Same. subst a. tauto.
    + assert (a <> d).
      { intros ->. unfold name_eqb in Same. now rewrite term_eqb_refl in Same. }
      intuition discriminate.
Qed.

Lemma auxiliary_reads_exact bs b i d :
  In b bs -> In i (fb_insts b) -> captured d i ->
  (nm_mem d (auxiliary_reads bs) = true <-> In d (flat_map fused_reads bs)).
Proof.
  intros Block Here Capture. unfold auxiliary_reads.
  assert (Present : existsb (fun b => existsb auxiliary (fb_insts b)) bs = true).
  { apply existsb_exists. exists b. split; [exact Block|].
    apply existsb_exists. exists i. split; [exact Here|destruct Capture; reflexivity]. }
  rewrite Present. clear Block Here Capture Present.
  assert (Combine : forall m : nmap unit,
    fold_left (fun m b => fold_left (fun m n => nm_add n tt m) (fused_reads b) m) bs m =
    fold_left (fun m n => nm_add n tt m) (flat_map fused_reads bs) m).
  { induction bs; intro m; [reflexivity|]. cbn [fold_left flat_map].
    now rewrite fold_left_app, IHbs. }
  rewrite Combine, reads_set. unfold nm_mem. rewrite nm_find_empty. intuition discriminate.
Qed.

Theorem auxiliary_erased sy payload bs b i d :
  In b bs -> In i (fb_insts b) -> captured d i ->
  (lower_inst sy payload (auxiliary_reads bs) i = Some (PAbi []) <->
   forall block, In block bs ->
     ~ In d (jump_uses (fb_jump block)) /\
     (forall x k pairs, In (Phi x k pairs) (fb_phis block) ->
         ~ In d (value_temps (map snd pairs))) /\
     (forall fi, In fi (fb_insts block) -> ~ In d (finst_uses fi))).
Proof.
  intros Block Here Capture.
  assert (Drop : lower_inst sy payload (auxiliary_reads bs) i = Some (PAbi []) <->
      ~ In d (flat_map fused_reads bs)).
  { rewrite <- (auxiliary_reads_exact _ _ _ _ Block Here Capture).
    destruct Capture; cbn [lower_inst]; destruct (nm_mem _ _); intuition discriminate. }
  rewrite Drop, in_flat_map. split.
  - intros Dead block Member.
    assert (NoneRead : ~ In d (fused_reads block)) by (intro Read; apply Dead; eauto).
    unfold fused_reads in NoneRead.
    rewrite !in_app_iff, !in_flat_map in NoneRead.
    split; [tauto|]. split.
    + intros x k pairs At Read. apply NoneRead. right. left. exists (Phi x k pairs). auto.
    + intros fi At Read. apply NoneRead. right. right. eauto.
  - intros NoReads (block & Member & Read).
    destruct (NoReads block Member) as (Jump & Phis & Body).
    unfold fused_reads in Read. rewrite !in_app_iff, !in_flat_map in Read.
    destruct Read as [Used|[([x k pairs] & At & Used)|(fi & At & Used)]].
    + exact (Jump Used).
    + exact (Phis _ _ _ At Used).
    + exact (Body _ At Used).
Qed.
