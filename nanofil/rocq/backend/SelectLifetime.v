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

Lemma select_names ls rs p : distinct ls rs -> distinct (filter p ls) rs.
Proof.
  induction ls as [|[x [b|]] ls IH]; simpl; intro H; auto.
  - destruct H as (Obj & New & Rest). destruct (p _); [|auto]. simpl. split; [exact Obj|].
    split; [|auto]. intro Bad. apply in_map_iff in Bad as (v & Eq & Member).
    apply filter_In in Member as [Member _]. apply New. rewrite <- Eq. now apply in_map.
  - destruct (p _); apply IH; assumption.
Qed.

Lemma grow ls rs b q : object_region b rs = None -> distinct ls rs ->
  distinct ls (mkRegion b (addr b + req_extent q) (req_kind q) Live :: map (retire q (addr b)) rs) /\ ~ In (Some b) (map snd ls).
Proof.
  intros New H. split.
  - eapply transport; [exact H|]. intros y _ (r & At & K & L). exists r. cbn [object_region r_id].
    destruct (oid_eqb b y) eqn:E; [apply oid_eqb_eq in E; subst; congruence|].
    rewrite lookup_retire, At. cbn [option_map]. unfold retire,victim. rewrite K. destruct (req_kind q); auto.
  - induction ls as [|[x [y|]] ls IH]; simpl in *; try tauto.
    + destruct H as ((r & At & _) & _ & Tail). intros [Eq|InY]; [injection Eq as ->; congruence|exact (IH Tail InY)].
    + intros [Bad|InB]; [discriminate|exact (IH H InB)].
Qed.

(** The outside deallocator has no obligation to preserve stack
    regions in an arbitrary IR environment. We first handle functions
    that do not call out or enter another function. *)
Definition internal i := match i with Call _ _ _ | RawCall _ _ _ => false | _ => true end.
Definition leaf f := forallb (fun b => forallb internal (b_insts b)) (fn_blocks f).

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

Definition active c := c_callers c = [] /\ leaf (fr_fn (c_frame c)) = true /\
  named (fr_fn (c_frame c)) (fr_locals (c_frame c)) /\
  distinct (fr_locals (c_frame c)) (m_regions (c_mem c)) /\
  match fr_at (c_frame c) with Exec _ xs _ => forallb internal xs = true | _ => True end.

Lemma checked ge fr m i out od : doomed_result ge fr m i out = Some od ->
  fst od = out \/ (exists e, fst od = IContinue e (fr_locals fr) m) \/ exists o, fst od = IStop o.
Proof.
  intro D. destruct (fr_doomed fr) eqn:Why.
  - exact (proj2 (doomed_result_doomed ge fr m i out od ltac:(congruence) D)).
  - destruct (doomed_result_fresh _ _ _ _ _ _ Why D) as [->|(env & w & ->)]; cbn; eauto.
Qed.

Lemma next ge c d : step ge c = Next d -> active c -> active d.
Proof.
  intros H (Stack & Leaf & Names & Live & Point).
  destruct (fr_at (c_frame c)) as [xs b|b from|b [|i rest] j] eqn:At.
  - unfold step in H. rewrite At in H. cases H; unstuck H; injection H as <-; repeat split; auto.
  - destruct (step_enter _ _ _ _ _ At H) as (blk & e & B & _ & ->).
    unfold active. cbn. repeat split; auto. unfold leaf in Leaf.
    exact (proj1 (forallb_forall _ _) Leaf blk (proj1 (find_block_in _ _ _ B))).
  - unfold step in H. rewrite At in H. unfold jump_step,edge_step,return_step in H. rewrite Stack in H.
    cases H; unstuck H; injection H as <-; repeat split; auto.
  - apply Bool.andb_true_iff in Point as [Local Tail].
    destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_next _ _ _ _ _ _ _ N) as [(e & ls & m & Eq & ->)|(g & args & pd & fr & Eq & _)];
      destruct (checked _ _ _ _ _ _ D) as [F|[(env & F)|(o & F)]]; rewrite F in Eq; try discriminate.
    + rewrite Eq in I. unfold active. cbn. rewrite (inst_step_locals _ _ _ _ _ _ _ I), (continues _ _ _ _ _ _ _ Local I). auto.
    + injection Eq as _ <- <-. repeat split; auto.
    + rewrite Eq in I. destruct (inst_step_call_shape _ _ _ _ _ _ _ I) as [_ [(r & v & a & ->)|(r & v & a & ->)]]; discriminate.
Qed.

(** A heap allocation or argument snapshot leaves the local names
    alone. A stack allocation also records its base under one name. *)
Lemma allocate ge c q k base : step ge c = Fresh q k -> fresh (c_mem c) q base -> active c -> active (k base).
Proof.
  intros H _ (Stack & Leaf & Names & Live & Point).
  destruct (grow _ _ _ q (unused_id _ base) Live) as [Kept FreshBase].
  unfold active. rewrite (step_fresh_regions _ _ _ _ H). cbn [allocated m_regions].
  destruct (fr_at (c_frame c)) as [xs b|b from|b [|i rest] j] eqn:At.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (S & F & L & _ & A).
    rewrite S,F,L,A. auto.
  - exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - unfold step in H. rewrite At in H. exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ H)).
  - apply Bool.andb_true_iff in Point as [_ Tail].
    destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ N) as (cont & Eq & State).
    destruct (doomed_result_out _ _ _ _ _ _ D) as [F|[(env & ls & F)|(o & F)]]; rewrite F in Eq; try discriminate.
    rewrite Eq in I. rewrite State. destruct (cont base) as [[env ls] m] eqn:Result. cbn.
    split; [auto|]. split; [auto|].
    destruct (inst_step_fresh_shape _ _ _ _ _ _ I) as [(d & cls & al & args & -> & L)|(x & size & -> & L)];
      specialize (L base); rewrite Result in L; cbn in L; rewrite L; auto.
    cbn [inst_step] in I. cases I; injection I as <- _. split; [now apply bind_name|]. split; [|exact Tail]. unfold put. cbn [distinct].
    split; [exists (mkRegion (new_id (c_mem c) base) (base + size) Memory.Stack Memory.Live); cbn [allocated m_regions object_region r_id]; now rewrite oid_eqb_refl|].
    split; [|now apply select_names]. intro Bad. apply in_map_iff in Bad as (v & E & Member).
    apply filter_In in Member as [Member _]. apply FreshBase. rewrite <- E. now apply in_map.
Qed.

Lemma run ge c d : OpenIR.open_reachable LinkedIR.E_boundary ge c d -> active c -> active d.
Proof.
  induction 1; auto. destruct H as [c d S|c site xs o m e Site Args Eff Bind].
  - destruct S; [eapply next|eapply allocate]; eassumption.
  - intros (_ & _ & _ & _ & Point). destruct (OpenIR.site_instruction _ _ _ Site) as (_ & i & At & Kind).
    rewrite At in Point. destruct Kind as [->|[q ->]]; discriminate.
Qed.

(** The caller may still have pointers into the heap. To show that
    freeing the locals leaves those objects alone, we need a declared
    name for each local base and a distinct live object at that base. *)
Theorem release w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> reached md ge c l ->
  leaf (call_function c) = true -> named (lf_fn (lc_frame l)) (lf_locals (lc_frame l)) /\
  distinct (lf_locals (lc_frame l)) (m_regions (lc_mem l)).
Proof.
  intros V Plain Reads Env Ready Path Leaf.
  destruct (reached_live _ _ _ _ _ V Plain Reads Env Ready Path)
    as (d & Link & _ & fuel & init & first & (fr & st & Frame & _ & -> & _) & Run).
  assert (Start : active (mkConfig fr [] (call_memory c) fuel)).
  { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. unfold active. cbn [c_frame c_callers fr_locals c_mem fr_fn fr_at]. repeat split; auto.
    - apply start_names.
    - clear -c. induction (local_objects (call_function c)) as [|[x size] xs IH]; cbn; auto.
    - destruct (variadic_func _); exact I. }
  destruct (run _ _ _ Run Start) as (_ & _ & Names & Live & _). inversion Link; subst. now split.
Qed.
