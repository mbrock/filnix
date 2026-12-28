(** The allocator scans a block forward to find its
    first reads and all of its writes. The validation
    proof reads the same instructions backward to find
    what they need. We prove that the two computations
    agree for any set of register candidates. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets RegsLiveTotal.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition kept keep t := keep_pred keep t = true.

Lemma filter_selected keep names t :
  In t (filter_keep_acc keep names []) <-> kept keep t /\ In t names.
Proof.
  rewrite filter_keep_acc_eq. cbn [rev app]. rewrite filter_In. unfold kept. tauto.
Qed.

Lemma selected_phi_defs keep phis t :
  In t (rblock_phi_defs_acc keep phis []) <-> kept keep t /\ In t (phi_defs_raw phis).
Proof.
  rewrite (proj2 (rblock_phi_defs_spec _ _ _)), filter_selected.
  unfold phi_defs_raw. cbn [In]. tauto.
Qed.

Lemma selected_phi_sources keep i phis t :
  In t (rblock_phi_edge_uses_acc keep i phis []) <->
  kept keep t /\ In t (phi_edge_uses_raw i phis).
Proof.
  rewrite (proj2 (rblock_phi_edge_uses_spec _ _ _ _)).
  assert (Pick : In t (phi_edge_uses_raw i phis) <->
    exists d ps, In (d,ps) phis /\ lookup_phi_edge_src i ps = Some t).
  { induction phis as [|[d ps] more IH]; cbn [phi_edge_uses_raw In].
    - split; [contradiction|]. intros (x & us & [] & _).
    - destruct (lookup_phi_edge_src i ps) as [u|] eqn:Here.
      + cbn [In]. rewrite IH. split.
        * intros [<-|(x & us & Later & At)].
          -- exists d,ps. split; [now left|exact Here].
          -- exists x,us. split; [now right|exact At].
        * intros (x & us & [Eq|Later] & At).
          -- injection Eq as <- <-. left. congruence.
          -- right. now exists x,us.
      + rewrite IH. split.
        * intros (x & us & Later & At). exists x,us. split; [now right|exact At].
        * intros (x & us & [Eq|Later] & At).
          -- injection Eq as <- <-. congruence.
          -- now exists x,us. }
  rewrite Pick. split.
  - intros [[]|(d & ps & Here & Edge & Used)]. apply filter_selected in Used as [Kept _].
    split; [exact Kept|]. now exists d,ps.
  - intros [Kept (d & ps & Here & Edge)]. right. exists d,ps. split; [exact Here|].
    split; [exact Edge|]. apply filter_selected. split; [exact Kept|now left].
Qed.

Lemma absent_defs defs kill t :
  defs_kill_sync defs kill -> (zmap_find_nat t defs = None <-> ~ In t kill).
Proof.
  intro Sync. rewrite <- (Sync t). destruct (zmap_find_nat _ _); intuition discriminate.
Qed.

Lemma before_definition defs gen kill t keep uses :
  defs_kill_sync defs kill ->
  (In t (gk_uses_step (filter_keep_acc keep uses []) defs gen) <->
   In t gen \/ (kept keep t /\ ~ In t kill /\ In t uses)).
Proof.
  intro Sync. rewrite (gk_uses_step_spec _ _ _ _ (or_intror I)), filter_selected,
    (absent_defs _ _ _ Sync). tauto.
Qed.

Definition writes ris := flat_map ri_defs ris.

(** ## Finishing the scan

    The final jump can read a temporary, just like
    an instruction. We include these reads in the
    induction so that an empty suffix has the right
    demand. *)

Lemma scan_demands keep ris jump defs gen kill :
  defs_kill_sync defs kill ->
  let '(final,reads,stores) := gk_insts_step keep ris defs gen kill in
  forall t,
    (In t (gk_uses_step (filter_keep_acc keep jump []) final reads) <->
     In t gen \/ (kept keep t /\ ~ In t kill /\ In t (insts_need ris jump))) /\
    (In t stores <-> In t kill \/ (kept keep t /\ In t (writes ris))).
Proof.
  revert defs gen kill. induction ris as [|ri ris IH]; intros defs gen kill Sync.
  - cbn [gk_insts_step insts_need writes flat_map]. intro t.
    rewrite (before_definition _ _ _ _ _ _ Sync). cbn [In]. tauto.
  - cbn [gk_insts_step].
    pose proof (gk_defs_step_spec (filter_keep_acc keep (ri_defs ri) []) defs kill Sync)
      as [Synced Adds].
    destruct (gk_defs_step _ _ _) as [middle changed]. cbn [fst snd] in Synced, Adds.
    specialize (IH middle (gk_uses_step (filter_keep_acc keep (ri_uses ri) []) defs gen)
      changed Synced).
    destruct (gk_insts_step _ _ _ _ _) as [[final reads] stores].
    intro t. specialize (IH t). rewrite (before_definition _ _ _ _ _ _ Sync), Adds,
      filter_selected in IH.
    cbn [insts_need]. unfold writes in *. cbn [flat_map].
    rewrite !in_app_iff, live_without_list_in. tauto.
Qed.


Definition generated rb t :=
  ~ In t (phi_defs_raw (rb_phis rb)) /\ In t (insts_need (rb_insts rb) (rb_jump_uses rb)).

Definition killed rb t :=
  In t (phi_defs_raw (rb_phis rb)) \/ In t (writes (rb_insts rb)).

Theorem block_demands keep rb t :
  (In t (fst (rblock_gen_kill keep rb)) <-> kept keep t /\ generated rb t) /\
  (In t (snd (rblock_gen_kill keep rb)) <-> kept keep t /\ killed rb t).
Proof.
  assert (Empty : defs_kill_sync (ZMap.empty unit) []).
  { intro i. unfold zmap_find_nat. rewrite ZF.empty_o. cbn [In]. tauto. }
  unfold rblock_gen_kill.
  pose proof (gk_defs_step_spec (rblock_phi_defs_acc keep (rb_phis rb) [])
    (ZMap.empty unit) [] Empty) as [Synced Added].
  destruct (gk_defs_step _ _ _) as [start initial]. cbn [fst snd] in Synced, Added.
  pose proof (scan_demands keep (rb_insts rb) (rb_jump_uses rb) start [] initial Synced)
    as Scan.
  destruct (gk_insts_step _ _ _ _ _) as [[final reads] stores].
  specialize (Scan t). rewrite Added, selected_phi_defs in Scan.
  cbn [fst snd]. rewrite !(proj2 (nset_of_list_spec _)).
  unfold generated, killed. cbn [In] in Scan. tauto.
Qed.

Lemma need_extra ris jump more t :
  In t (insts_need ris (jump ++ more)) <->
  In t (insts_need ris jump) \/ (In t more /\ ~ In t (writes ris)).
Proof.
  induction ris as [|ri ris IH].
  - cbn [insts_need writes flat_map In]. rewrite in_app_iff. tauto.
  - cbn [insts_need]. unfold writes in *. cbn [flat_map].
    rewrite !in_app_iff, !live_without_list_in, IH. tauto.
Qed.

Definition demanded rb (extra : list nat) :=
  live_without_list (phi_defs_raw (rb_phis rb))
    (insts_need (rb_insts rb) (rb_jump_uses rb ++ extra)).

Lemma demanded_spec rb extra t :
  In t (demanded rb extra) <->
  generated rb t \/ (In t extra /\ ~ killed rb t).
Proof.
  unfold demanded, generated, killed. rewrite live_without_list_in, need_extra. tauto.
Qed.
