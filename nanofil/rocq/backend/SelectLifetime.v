(** Why can the machine discard a [[frame]] without clearing a heap
    header for each local object? The compiler gives each local object
    space in the frame and never hands its address to the caller.

    A function may read or write a local object by name. It cannot
    return the address from [CheckLocal] or save it in the heap.
    The validator requires a pointer (class P) for either use, while
    the check gives the function a proof (class A).

    The IR must still find every local object alive when it returns.
    Each allocation picks a fresh base, so invalidating one object
    leaves every remaining object alive. *)

From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Steps Identity Walk.
From Backend Require Import Located LocatedAllocation Gimso SelectDriver SelectLiveness.
Import ListNotations.

Definition here rs b := exists r, object_region b rs = Some r /\ r_kind r = Stack /\ r_life r = Live.

Fixpoint distinct (ls : list (name * option oid)) (rs : list region) : Prop :=
  match ls with
  | [] => True
  | (_,None)::rest => distinct rest rs
  | (_,Some b)::rest => here rs b /\ ~ In (Some b) (map snd rest) /\ distinct rest rs
  end.

Lemma transport ls rs rs' : distinct ls rs ->
  (forall b, In (Some b) (map snd ls) -> here rs b -> here rs' b) -> distinct ls rs'.
Proof.
  induction ls as [|[x [b|]] ls IH]; simpl; intros H Keep; auto.
  - destruct H as (Obj & New & Rest). split; [apply Keep; auto|]. split; auto.
Qed.

Lemma ends ls m : distinct ls (m_regions m) -> exists m', invalidate_locals ls m = Some m'.
Proof.
  revert m. induction ls as [|[x [b|]] ls IH]; intros m H; [now exists m| |now apply IH].
  destruct H as ((r & At & Kind & Life) & New & Rest).
  set (dead := mkRegion b (addr b) Stack Freed).
  assert (Eq : replace_region b dead (m_regions m) = Some (dead :: remove_region b (m_regions m)))
    by (unfold replace_region; now rewrite At).
  unfold dead in Eq. unfold invalidate_locals. cbn [fold_left snd]. rewrite At. cbn. rewrite Kind,Life,Eq.
  apply IH. eapply transport; [exact Rest|]. intros y InY (s & Y & K & L).
  exists s. cbn [m_regions]. rewrite (object_region_replace _ _ _ _ _ Eq eq_refl).
  destruct (oid_eqb y b) eqn:E; [apply oid_eqb_eq in E; subst; contradiction|auto].
Qed.

Definition internal i := match i with Call _ _ _ | RawCall _ _ _ => false | _ => true end.

Lemma continues ge fr m i e ls m' : internal i = true -> inst_step ge fr m i = Some (IContinue e ls m') ->
  m_regions m' = m_regions m.
Proof.
  intros Local H. destruct i; try discriminate Local.
  1: destruct (special_let o) eqn:Es;
       [destruct o; try discriminate Es | rewrite (inst_step_let _ _ _ _ _ _ _ Es) in H].
  all: unfold inst_step, bind_res, store_out in H; cases H; inversion H; subst;
    first [reflexivity | eapply op_res_regions; eassumption | eapply store_res_regions; eassumption
          | eapply pointer_store_effects_regions; eassumption].
Qed.

Definition named f (ls : list (name * option oid)) := forall x value, In (x,value) ls ->
  exists n, In (x,n) (local_objects f) /\ lookup x ls = Some value.

Lemma start_names f : named f (map (fun p => (fst p,@None oid)) (local_objects f)).
Proof.
  intros x value Member. apply in_map_iff in Member as ([y n] & Eq & Member). injection Eq as -> ->.
  exists n. split; [assumption|]. induction (local_objects f) as [|[z k] rest IH]; [contradiction|].
  simpl. destruct (name_eqb x z) eqn:E; [reflexivity|]. apply IH.
  destruct Member as [Eq|M]; [injection Eq as -> _; now rewrite name_eqb_refl in E|exact M].
Qed.

Lemma bind_name f ls x base : named f ls -> lookup x ls = Some None -> named f (put x (Some base) ls).
Proof.
  intros Names Found y v Member. rewrite lookup_put_name. destruct Member as [Eq|Old].
  - injection Eq as <- <-. rewrite name_eqb_refl.
    assert (Here : In (x,@None oid) ls).
    { clear Names. induction ls as [|[z b] rest IH]; [discriminate|]. simpl in *.
      destruct (name_eqb x z) eqn:E; [apply term_eqb_eq in E; subst; left; congruence|auto]. }
    destruct (Names _ _ Here) as (n & M & _). now exists n.
  - apply filter_In in Old as [Old Away]. cbn [fst] in Away. apply Bool.negb_true_iff in Away.
    rewrite name_eqb_sym,Away. now apply Names.
Qed.

Lemma checked ge fr m i out od : doomed_result ge fr m i out = Some od ->
  fst od = out \/ (exists e, fst od = IContinue e (fr_locals fr) m) \/ exists o, fst od = IStop o.
Proof.
  intro D. destruct (fr_doomed fr) eqn:Why.
  - exact (proj2 (doomed_result_doomed ge fr m i out od ltac:(congruence) D)).
  - destruct (doomed_result_fresh _ _ _ _ _ _ Why D) as [->|(env & w & ->)]; cbn; eauto.
Qed.

From Backend Require SelectLocalState.
(** A call saves the caller's local bindings. Neither a nested call nor
    an imported function can insert another binding in that saved list. *)
Fixpoint single (ls : list (name * option oid)) : Prop := match ls with
  | [] => True
  | (x,None)::rest => single rest
  | (x,Some b)::rest => ~ In (x,Some b) rest /\ single rest
  end.

Definition bindings_ok f ls := named f ls /\ single ls.
Definition stack_ok c := bindings_ok (fr_fn (c_frame c)) (fr_locals (c_frame c)) /\
  Forall (fun p => bindings_ok (fr_fn (fst p)) (fr_locals (fst p))) (c_callers c).

Lemma bindings_start f : bindings_ok f (map (fun p => (fst p,@None oid)) (local_objects f)).
Proof. split; [apply start_names|]. induction (local_objects f) as [|[x n] xs IH]; cbn; auto. Qed.

Lemma bindings_put f ls x b : bindings_ok f ls -> lookup x ls = Some None ->
  bindings_ok f (put x (Some b) ls).
Proof.
  intros [Known Once] Unset. split; [now apply bind_name|]. unfold put. cbn [single]. split.
  - intro I. apply filter_In in I as [_ Away]. cbn [fst] in Away. now rewrite name_eqb_refl in Away.
  - clear Known Unset. induction ls as [|[y [a|]] rest IH]; cbn in *; auto.
    + destruct Once as [New Tail]. destruct (negb _); [|auto]. split; [|auto].
      intro InOld. apply filter_In in InOld. tauto.
    + destruct (negb _); auto.
Qed.

Lemma names_jump ge c l j d : jump_step ge c l j = Next d -> stack_ok c -> stack_ok d.
Proof.
  unfold jump_step,edge_step. intros H B. cases H; unstuck H; try solve [injection H as <-; exact B].
  all: try injection H as H.
  all: unfold return_step in H; apply or_stuck_next in H;
    destruct (invalidate_locals _ _) as [u|] eqn:Clean; [|discriminate];
    destruct (c_callers c) as [|[caller pd] cs] eqn:S; [discriminate|];
    destruct B as [_ B]; rewrite S in B; inversion B; subst; cases H; injection H as <-; split; assumption.
Qed.

Lemma names_next ge c d : step ge c = Next d -> stack_ok c -> stack_ok d.
Proof.
  intros H B. destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - unfold step in H. rewrite At in H. destruct xs; [injection H as <-; exact B|]. destruct (negb _); discriminate.
  - destruct (step_enter _ _ _ _ _ At H) as (blk & e & _ & _ & ->). exact B.
  - unfold step in H. rewrite At in H. eapply names_jump; eassumption.
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_next _ _ _ _ _ _ _ N) as [(e & ls & t & Eq & ->)|(g & args & pd & fr & Eq & Frame & ->)];
      destruct (checked _ _ _ _ _ _ D) as [F|[(env & F)|(o & F)]]; rewrite F in Eq; try discriminate.
    + rewrite Eq in I. rewrite (inst_step_locals _ _ _ _ _ _ _ I). exact B.
    + injection Eq as _ <- <-. exact B.
    + destruct args as [xs packet]. unfold packet_frame in Frame. destruct (_ <? _)%nat; [discriminate|].
      destruct (fn_blocks g); [discriminate|]. injection Frame as <-. split; [apply bindings_start|]. constructor; apply B.
Qed.

Lemma names_allocate ge c q k base : step ge c = Fresh q k -> stack_ok c -> stack_ok (k base).
Proof.
  intros H B. destruct (fr_at (c_frame c)) as [xs b|b from|b [|i rest] j] eqn:At.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (S & F & L & _).
    unfold stack_ok. now rewrite S,F,L.
  - exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - unfold step in H. rewrite At in H. exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ N) as (cont & Eq & State).
    destruct (doomed_result_out _ _ _ _ _ _ D) as [F|[(env & ls & F)|(o & F)]]; rewrite F in Eq; try discriminate.
    rewrite Eq in I. rewrite State. destruct (cont base) as [[env ls] m] eqn:Result.
    destruct (inst_step_fresh_shape _ _ _ _ _ _ I) as [(d & cls & al & args & -> & L)|(x & size & -> & L)];
      specialize (L base); rewrite Result in L; cbn in L; rewrite L; [exact B|].
    cbn [inst_step] in I. cases I; injection I as <- _. split; [apply bindings_put; [apply B|assumption]|apply B].
Qed.

Lemma names_run ge c d : OpenIR.open_reachable LinkedIR.E_boundary ge c d -> stack_ok c -> stack_ok d.
Proof.
  induction 1; auto. destruct H as [c d S|c site xs o m e Site Args Eff Bind].
  - destruct S; [eapply names_next|eapply names_allocate]; eassumption.
  - exact (fun H => H).
Qed.

Theorem reached_names w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> reached md ge c l ->
  bindings_ok (lf_fn (lc_frame l)) (lf_locals (lc_frame l)).
Proof.
  intros V Plain Reads Env Ready Path.
  destruct (reached_live _ _ _ _ _ V Plain Reads Env Ready Path)
    as (d & Link & _ & fuel & init & first & (fr & st & Frame & _ & -> & _) & Run).
  assert (Start : stack_ok (mkConfig fr [] (call_memory c) fuel)).
  { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. split; [apply bindings_start|constructor]. }
  destruct (names_run _ _ _ Run Start) as [Names _]. inversion Link; subst. exact Names.
Qed.

Lemma installed_distinct f ls rs : bindings_ok f ls -> SelectLocalState.unique_bases f ls ->
  (forall x b, In (x,Some b) ls -> here rs b) -> distinct ls rs.
Proof.
  intros [Names Once] Unique Installed.
  assert (Only : forall x y b, In (x,Some b) ls -> In (y,Some b) ls -> x = y).
  { intros x y b A B. destruct (Names _ _ A) as (n & N & X), (Names _ _ B) as (m & M & Y).
    eapply Unique; eassumption. }
  clear Names Unique. induction ls as [|[x [b|]] rest IH]; cbn in *; auto.
  - destruct Once as [New Tail]. split; [eapply Installed; now left|]. split.
    + intros Bad. apply in_map_iff in Bad as ([y v] & E & M). cbn in E. subst v.
      rewrite (Only x y b (or_introl eq_refl) (or_intror M)) in New. contradiction.
    + apply IH; eauto.
  - apply IH; eauto.
Qed.
