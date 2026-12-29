(** A function can change bytes without changing any object's bounds.
    We follow the IR call stack to show that the selected functions
    preserve the region table, including when they return. This lets
    us apply the validator's rule for replaying a dominating check. *)

From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Runtime Machine
  Walk Steps Identity Invariant Single Persistence.
From Backend Require Import LocatedRestrictions LocatedRegionSites.
Import ListNotations.

(** An ordinary instruction can write a payload or a shadow word.
    Only an external call to free could also change the region table. *)
Lemma continue_regions ge md fr m i e ls m' : ge_module ge = md -> internal md i ->
  inst_step ge fr m i = Some (IContinue e ls m') -> m_regions m' = m_regions m.
Proof.
  intros G Inside H. destruct i.
  1: destruct (special_let o) eqn:Es;
       [destruct o; try discriminate Es | rewrite (inst_step_let _ _ _ _ _ _ _ Es) in H].
  all: unfold inst_step, bind_res, store_out in H; cases H; inversion H; subst;
    first [reflexivity | eapply op_res_regions; eassumption | eapply store_res_regions; eassumption |
      eapply pointer_store_effects_regions; eassumption |
      destruct Inside as [g Found]; pose proof (defined_call ge _ _ _ eq_refl Found); congruence].
Qed.

Definition plain_frame fr := fr_locals fr = [] /\ forall xs l, fr_at fr <> Snapshot xs l.
Definition plain_stack c := plain_frame (c_frame c) /\ Forall (fun fp => plain_frame (fst fp)) (c_callers c).

(** No selected function needs an argument snapshot or a local object.
    We record both facts when the call creates the frame. *)
Lemma enter_plain md f xs fr : fixed_regions md -> In (IFunc f) md -> packet_frame f xs = Some fr -> plain_frame fr.
Proof.
  intros Fixed Member Frame. destruct (Fixed f Member) as [Var Body].
  assert (Empty : local_objects f = []).
  { destruct (local_objects f) as [|x rest] eqn:E; [reflexivity|].
    assert (Here : In x (local_objects f)) by (rewrite E; now left).
    apply in_flat_map in Here as (b & B & Here). apply in_flat_map in Here as (i & I & Here).
    specialize (Body _ B _ I). destruct i; contradiction. }
  destruct xs. unfold packet_frame in Frame. rewrite Var,Empty in Frame.
  destruct (Nat.ltb _ _), (fn_blocks f); try discriminate. injection Frame as <-.
  split; [reflexivity|discriminate].
Qed.

Lemma return_regions c o c' : plain_stack c -> return_step c o = Next c' ->
  plain_stack c' /\ m_regions (c_mem c') = m_regions (c_mem c).
Proof.
  intros [[Empty _] Stack] Step. unfold return_step in Step. rewrite Empty in Step.
  apply or_stuck_next in Step. cbn [invalidate_locals fold_left] in Step.
  destruct (c_callers c) as [|[caller pd] tail]; [discriminate|].
  inversion Stack as [|? ? [L P] T]; subst. cases Step; inversion Step; subst.
  all: exact (conj (conj (conj L P) T) eq_refl).
Qed.

(** A [[doomed]] frame may continue after a failed speculative check.
    This step preserves the same table as an ordinary continuation. *)
Lemma fixed_step ge md c d : ge_module ge = md -> fixed_regions md -> shaped md (c_frame c) ->
  plain_stack c -> step_rel ge c d -> step ge c = Next d /\ plain_stack d /\
    m_regions (c_mem d) = m_regions (c_mem c).
Proof.
  intros G Fixed Shape Plain Move. pose proof Plain as [[L P] Stack].
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - exfalso. exact (P xs l eq_refl).
  - destruct Move as [c d Step|c q k base Step Fresh]; [|exfalso; eapply step_enter_fresh; eassumption].
    split; [exact Step|]. destruct (step_enter _ _ _ _ _ At Step) as (b & e & _ & _ & ->).
    repeat split; try assumption; discriminate.
  - destruct Move as [c d Step|c q k base Step Fresh]; unfold step in Step; rewrite At in Step.
    2: exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ Step)).
    split; [unfold step; now rewrite At|].
    destruct (InterpSingle.I.jump_step_next _ _ _ _ _ Step) as [(t & _ & ->)|(_ & o & Return)].
    + repeat split; try assumption; discriminate.
    + exact (return_regions _ _ _ Plain Return).
  - destruct (shaped_exec _ _ _ _ _ Shape At) as (Member & _ & b & ix & B & _ & Suffix & _).
    destruct (find_block_in _ _ _ B) as [Bin _].
    destruct (skipn_cons _ _ _ _ _ (eq_sym Suffix)) as (N & _).
    pose proof (proj2 (Fixed _ Member) _ Bin _ (nth_error_In _ _ N)) as Inside.
    destruct Move as [c d Step|c q k base Step Fresh];
      destruct (step_exec_cons _ _ _ _ _ _ _ At Step ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & Inst & Doom & Next).
    2: { destruct (inst_next_fresh _ _ _ _ _ _ _ _ Next) as (k0 & O & _).
         destruct (doomed_result_out _ _ _ _ _ _ Doom) as [Eq|[(e & ls & Eq)|(o & Eq)]]; try congruence.
         rewrite Eq in O. subst out. destruct (inst_step_fresh_shape _ _ _ _ _ _ Inst)
           as [(? & ? & ? & ? & -> & _) | (? & ? & -> & _)]; contradiction. }
    split; [exact Step|]. destruct (inst_next_next _ _ _ _ _ _ _ Next)
      as [(e & ls & m & O & ->)|(g & args & pd & callee & O & Frame & ->)].
    + assert (Same : ls = fr_locals (c_frame c) /\ m_regions m = m_regions (c_mem c)).
      { assert (Pass : fst od = out \/ exists e', fst od = IContinue e' (fr_locals (c_frame c)) (c_mem c)).
        { destruct (fr_doomed (c_frame c)) eqn:D.
          - destruct (doomed_result_doomed ge (c_frame c) _ _ _ _ ltac:(rewrite D; discriminate) Doom)
              as [_ [Eq|[Eq|[o Bad]]]]; auto; congruence.
          - destruct (doomed_result_fresh _ _ _ _ _ _ D Doom) as [->|(v & w & ->)]; simpl; eauto. }
        destruct Pass as [Eq|[v Eq]]; [|split; congruence].
        rewrite Eq in O. subst out. split; [eapply inst_step_locals|eapply continue_regions]; eassumption. }
      destruct Same as [-> M]. repeat split; try assumption; discriminate.
    + destruct (doomed_result_out _ _ _ _ _ _ Doom) as [Eq|[(e & ls & Eq)|(o & Eq)]]; try congruence.
      rewrite Eq in O. subst out. destruct (inst_step_call_shape _ _ _ _ _ _ _ Inst) as [Member' _].
      rewrite G in Member'. split; [split; [exact (enter_plain _ _ _ _ Fixed Member' Frame)|]|reflexivity].
      constructor; [split; [exact L|discriminate]|exact Stack].
Qed.

(** The validator replays earlier definitions using the objects that
    existed when each definition ran. An unchanged region table preserves
    every such object, regardless of writes to its payload. *)
Theorem fixed_run ge md c d : ge_module ge = md -> checked_module md -> fixed_regions md ->
  reachable ge c d -> plain_stack c -> sinv ge md c -> InterpPersistence.I.inv ge md (c,0%Z) ->
  objects_fit (m_regions (c_mem c)) -> plain_stack d /\ sinv ge md d /\
  InterpPersistence.I.inv ge md (d,0%Z) /\ m_regions (c_mem d) = m_regions (c_mem c).
Proof.
  intros G Valid Fixed Run. induction Run; intros Plain Inv Facts Fit.
  - destruct (fixed_step _ _ _ _ G Fixed (proj1 (proj1 Inv)) Plain H) as (Next & P & Same).
    split; [exact P|]. split.
    + exact (InterpSingle.next_sinv _ _ _ _ G Valid Next (persists_same _ _ Same) ltac:(now rewrite Same) Inv).
    + exact (conj (InterpPersistence.next_inv_fit _ _ _ _ _ G Valid Fit Next Facts) Same).
  - auto.
  - destruct (IHRun1 Plain Inv Facts Fit) as (P & I & F & Same).
    destruct (IHRun2 P I F ltac:(now rewrite Same)) as (Q & J & K & Last). rewrite <- Same. auto.
Qed.
