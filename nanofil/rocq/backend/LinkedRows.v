(** A stack object that a callee creates belongs to an active
    [[frame]] until that frame returns. We follow its name through nested
    calls so the final cleanup cannot leave a live local behind. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Steps
  Identity Validate ExternalCalls ExternalMachine Dominance Evidence.
From Backend Require Import OpenIR LinkedIR.
From Backend Require LocatedMemory SelectLocalFrame SelectLifetime.
Import ListNotations.
Local Open Scope Z_scope.

Definition slots := list (name * option oid).
Definition frames c := fr_locals (c_frame c) :: map (fun p => fr_locals (fst p)) (c_callers c).
Definition mentions b (fs : list slots) := exists ls, In ls fs /\ In (Some b) (map snd ls).
Definition owns b (fs : list slots) := exists ls x, In ls fs /\ lookup x ls = Some (Some b).
Definition dead b := mkRegion b (addr b) Stack Freed.
Record book m t fs : Prop := {
  kept_ids : persists m t;
  empty_rows : freed_empty (m_regions t);
  untouched : forall b r, object_region b (m_regions m) = Some r ->
    (r_kind r <> Heap \/ r_life r = Freed) -> object_region b (m_regions t) = Some r /\ ~ mentions b fs;
  created : forall b r, object_region b (m_regions m) = None -> object_region b (m_regions t) = Some r ->
    r_kind r = Heap \/ r = dead b \/ (r_kind r = Stack /\ r_life r = Live /\ owns b fs)
}.

Lemma begin_book m fs : freed_empty (m_regions m) -> (forall b, ~ mentions b fs) -> book m m fs.
Proof. intros Empty No. constructor; [apply persists_refl|assumption|auto|congruence]. Qed.

Lemma close_book m t : book m t [] -> rows m t.
Proof.
  intros [_ _ Old New]. split; [intros; now apply Old|].
  intros b r NoneB At. destruct (New b r NoneB At) as [H|[H|(_ & _ & ls & x & [] & _)]]; auto.
Qed.

Lemma reset_book m t fs gs : book m t fs -> (forall b, mentions b gs -> mentions b fs) ->
  (forall b, owns b fs -> owns b gs) -> book m t gs.
Proof.
  intros [P E Old New] Drop Keep. constructor; auto.
  - intros b r H K. destruct (Old _ _ H K) as [At N]. split; [exact At|auto].
  - intros b r H K. destruct (New _ _ H K) as [Y|[Y|[A [B C]]]]; auto 8.
Qed.

Lemma enter_book m t fs f args fr : book m t fs -> packet_frame f args = Some fr -> book m t (fr_locals fr::fs).
Proof.
  intros B Frame. destruct args. unfold packet_frame in Frame. destruct (_ <? _)%nat; [discriminate|].
  destruct (fn_blocks f) as [|blk rest]; [discriminate|]. injection Frame as <-. eapply reset_book; [exact B| |].
  - intros b (ls & [<-|InF] & Member); [|now exists ls]. cbn [fr_locals] in Member.
    rewrite map_map in Member. apply in_map_iff in Member as (? & Bad & _). discriminate.
  - intros b (ls & x & InF & Look). exists ls,x. auto using in_cons.
Qed.

Lemma append_book m u t fs : book m u fs -> book u t [] -> book m t fs.
Proof.
  intros [P _ Old New] B. destruct (close_book _ _ B) as [Same Born]. destruct B as [Q E _ _].
  constructor; [eapply persists_trans; eassumption|assumption| |].
  - intros b r At K. destruct (Old b r At K) as [Before N]. auto.
  - intros b r A Z. destruct (object_region b (m_regions u)) as [y|] eqn:Y.
    + destruct (New b y A Y) as [HeapY|[->|[K [Life Own]]]].
      * left. destruct (Q _ _ Y) as [Eq|Eq]; rewrite Z in Eq; injection Eq as ->; exact HeapY.
      * specialize (Same _ _ Y (or_intror eq_refl)). rewrite Z in Same. injection Same as ->. right. now left.
      * specialize (Same b y Y ltac:(left; congruence)). rewrite Z in Same. injection Same as ->. auto 8.
    + destruct (Born _ _ Y Z); auto.
Qed.

Lemma lifetime_book m t : lifetime_step m t -> ids m t -> freed_empty (m_regions m) -> book m t [].
Proof.
  intros Life Id Empty. constructor; [now apply lifetime_ids_persists| | |].
  - intros b r Z. destruct (Life b r Z) as (y & Y & [->|(_ & _ & ->)]); [now apply Empty|auto].
  - intros b r At K. destruct (Id b r At) as [y Y]. split; [|intros (? & [] & _)].
    destruct (Life b y Y) as (x & X & [->|[H [L _]]]); destruct K; congruence.
  - intros b r A Z. destruct (Life _ _ Z) as (y & Y & _). congruence.
Qed.

Lemma heap_step ge fr m i e ls t : ge_free ge = free_res -> inst_step ge fr m i = Some (IContinue e ls t) ->
  freed_empty (m_regions m) -> book m t [].
Proof.
  intros Free Step Empty. destruct (SelectLifetime.internal i) eqn:Internal.
  - pose proof (SelectLifetime.continues _ _ _ _ _ _ _ Internal Step) as Eq.
    apply lifetime_book; [intros b r At; rewrite Eq in At; exists r; auto|now apply ids_same|assumption].
  - destruct i; try discriminate Internal. all: unfold inst_step, external_call, indirect_free, free_return in Step; rewrite ?Free in Step;
      cases Step; inversion Step; subst; try solve [apply begin_book; [assumption|intros b (? & [] & _)]].
    all: match goal with H : free_res _ _ = Some (_,_) |- _ =>
      apply lifetime_book; [exact (free_res_lifetime _ _ _ _ H)| |assumption];
      intros b region_at_b At; pose proof (free_res_keeps_ids _ _ _ _ H b ltac:(congruence));
      destruct (object_region b (m_regions t)); [eauto|contradiction] end.
Qed.

Lemma cleaned ls u t b r : invalidate_locals ls u = Some t -> In (Some b) (map snd ls) ->
  object_region b (m_regions t) = Some r -> r_life r = Freed.
Proof.
  unfold invalidate_locals. revert u. induction ls as [|[x [a|]] ls IH]; simpl; intros u H Member At; [contradiction| |].
  - destruct (object_region a (m_regions u)) as [z|] eqn:Z; simpl in H; [|rewrite fold_left_none in H; discriminate].
    destruct (r_kind z),(r_life z); simpl in H; try (rewrite fold_left_none in H; discriminate).
    destruct (replace_region a _ (m_regions u)) as [rs|] eqn:R; simpl in H; [|rewrite fold_left_none in H; discriminate].
    destruct Member as [Eq|InTail]; [|eapply IH; eassumption]. injection Eq as ->.
    pose proof (proj1 (invalidate_locals_kept ls _ _ H) _ _ At) as (y & Y & [->|(_ & ->)]); [|reflexivity].
    cbn [m_regions] in Y. rewrite (object_region_replace _ _ _ _ _ R eq_refl),oid_eqb_refl in Y. now injection Y as <-.
  - destruct Member as [Bad|Member]; [discriminate|eapply IH; eassumption].
Qed.

Lemma leave_book m u t ls fs : book m u (ls::fs) -> invalidate_locals ls u = Some t -> book m t fs.
Proof.
  intros [P E Old New] Clean. pose proof (invalidate_locals_kept _ _ _ Clean) as Keep.
  constructor.
  - exact (persists_trans _ _ _ P (kept_ids_persists _ _ Keep (invalidate_locals_ids _ _ _ Clean))).
  - intros b r Z. destruct (proj1 Keep _ _ Z) as (y & Y & [->|(_ & ->)]); [now apply E|auto].
  - intros b r At K. destruct (Old b r At K) as [Before N]. split.
    + rewrite (proj1 (SelectLocalFrame.return_other ls b u t ltac:(intro I; apply N; exists ls; auto using in_eq) Clean)). exact Before.
    + intros (l & I & M). apply N. exists l. auto using in_cons.
  - intros b r A Z. destruct (proj1 Keep b r Z) as (y & Y & Change).
    destruct (New b y A Y) as [HeapY|[Eq|[K [Life (l & x & [<-|I] & Lookup)]]]].
    + left. destruct Change as [->|(_ & ->)]; exact HeapY.
    + subst y. destruct Change as [->|[Bad _]]; [auto|discriminate].
    + destruct Change as [Eq|(_ & ->)]; [|rewrite K; auto].
      destruct (lookup_some_in _ _ _ _ Lookup) as (key & _ & Here).
      pose proof (cleaned _ _ _ b _ Clean (in_map snd _ _ Here) Z). congruence.
    + destruct Change as [->|(_ & ->)]; [right; right; repeat split; auto; now exists l,x|rewrite K; auto].
Qed.

Lemma extend_book m u t q base fs gs : book m u fs ->
  m_regions t = m_regions (allocated u q base) ->
  (forall b, mentions b gs -> b = new_id u base \/ mentions b fs) ->
  (forall b, owns b fs -> owns b gs) ->
  (req_kind q = Heap \/ (req_kind q = Stack /\ owns (new_id u base) gs)) -> book m t gs.
Proof.
  intros [P E Old New] Eq Drop Keep Born. pose proof (unused_id u base) as Missing. constructor.
  - eapply persists_trans; [exact P|]. eapply persists_trans; [exact (allocated_persists u q base)|now apply persists_same].
  - rewrite Eq. intros b r At. cbn [allocated m_regions object_region r_id] in At. destruct (oid_eqb (new_id u base) b); [injection At as <-; discriminate|].
    rewrite lookup_retire in At. destruct (object_region b _) as [s|] eqn:F; [|discriminate]. injection At as <-.
    unfold retire. destruct (victim _ _ _); [cbn [r_end]; unfold r_base; now rewrite (proj1 (lookup_id _ _ _ F))|exact (E _ _ F)].
  - intros b r At K. destruct (Old b r At K) as [Before N]. split.
    + rewrite Eq, (lookup_old _ _ _ _ _ Before). unfold retire,victim.
      destruct (req_kind q),(r_kind r),(r_life r); intuition congruence.
    + intros M. destruct (Drop b M); congruence.
  - intros b r A Z. rewrite Eq in Z. cbn [allocated m_regions object_region r_id] in Z. destruct (oid_eqb (new_id u base) b) eqn:Eqb.
    + apply oid_eqb_eq in Eqb. subst b. injection Z as <-. cbn [r_kind r_life]. intuition.
    + rewrite lookup_retire in Z. destruct (object_region b (m_regions u)) as [s|] eqn:F; [|discriminate]. injection Z as <-.
      unfold retire. destruct (victim _ _ _); [now left|]. destruct (New b s A F) as [H|[H|[K [L Own]]]]; auto 8.
Qed.

Lemma grow_book ge m c q k base : book m (c_mem c) (frames c) -> step ge c = Fresh q k ->
  fresh (c_mem c) q base -> book m (c_mem (k base)) (frames (k base)).
Proof.
  intros B Step _. pose proof (step_fresh_regions _ _ _ _ Step base) as Eq.
  assert (HeapCase : frames (k base) = frames c -> req_kind q = Heap -> book m (c_mem (k base)) (frames (k base))).
  { intros Same H. eapply extend_book; [exact B|exact Eq|rewrite Same|rewrite Same|]; auto. }
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - destruct (step_snapshot_fresh _ _ _ _ _ _ At Step base) as (S & _ & L & _).
    apply HeapCase; [unfold frames; now rewrite L,S|]. unfold step in Step. rewrite At in Step.
    destruct xs; [discriminate|]. destruct (negb _); [discriminate|]. now injection Step as <- _.
  - exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At Step)).
  - unfold step in Step. rewrite At in Step. exact (False_rect _ (jump_step_not_fresh _ _ _ _ _ _ Step)).
  - destruct (step_exec_cons _ _ _ _ _ _ _ At Step ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_fresh _ _ _ _ _ _ _ _ N) as (cont & Out & State).
    destruct (doomed_result_out _ _ _ _ _ _ D) as [F|[(env & ls & F)|(o & F)]]; rewrite F in Out; try discriminate.
    rewrite Out in I. specialize (State base). destruct (cont base) as [[env ls] t] eqn:R.
    destruct (inst_step_fresh_shape _ _ _ _ _ _ I) as [(d & cls & al & args & -> & L)|(x & size & -> & L)];
      specialize (L base); rewrite R in L; cbn in L; subst ls.
    + apply HeapCase; [now rewrite State|]. rewrite inst_step_let in I by reflexivity.
      unfold bind_res in I. cases I; injection I as <- _.
      match goal with H : op_res _ _ _ _ = Some (OpAlloc _ _) |- _ =>
        unfold op_res,op_res_int in H; cases H; inversion H; reflexivity end.
    + cbn [inst_step] in I. destruct (lookup x (fr_locals (c_frame c))) as [[b|]|] eqn:Unbound; try discriminate.
      injection I as <- _. eapply extend_book; [exact B|exact Eq| | |]; rewrite State; unfold frames; cbn [fr_locals c_frame c_callers].
      * intros a (l' & [<-|Tail] & Member); [|right; exists l'; auto using in_cons].
        simpl in Member. destruct Member as [Y|Member]; [left; congruence|].
        apply in_map_iff in Member as (z & Y & M). apply filter_In in M as [M _]. right.
        exists (fr_locals (c_frame c)). split; [now left|]. apply in_map_iff. now exists z.
      * intros a (l' & y & [<-|Tail] & Look); [|exists l',y; auto using in_cons].
        eexists _,y. split; [now left|]. rewrite lookup_put_name. destruct (name_eqb y x) eqn:Same; auto.
        apply term_eqb_eq in Same. congruence.
      * right. split; [reflexivity|]. eexists _,x. split; [now left|apply lookup_put_same].
Qed.

Lemma jump_book ge m c l j d : book m (c_mem c) (frames c) -> jump_step ge c l j = Next d ->
  book m (c_mem d) (frames d).
Proof.
  unfold jump_step,edge_step. intros B H. cases H; unstuck H; try solve [injection H as <-; exact B].
  all: try injection H as H.
  all: unfold return_step in H; apply or_stuck_next in H;
    destruct (invalidate_locals _ _) as [u|] eqn:Clean; [|discriminate];
    destruct (c_callers c) as [|[caller pd] cs] eqn:S; [discriminate|];
    unfold frames in B; rewrite S in B; cases H; injection H as <-; exact (leave_book _ _ _ _ _ B Clean).
Qed.

Lemma core_book ge m c d : ge_free ge = free_res -> book m (c_mem c) (frames c) ->
  step_rel ge c d -> book m (c_mem d) (frames d).
Proof.
  intros Free B Step. destruct Step as [c d H|c q k base H Fresh]; [|eapply grow_book; eassumption].
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - unfold step in H. rewrite At in H. destruct xs; [injection H as <-; exact B|]. destruct (negb _); discriminate.
  - destruct (step_enter _ _ _ _ _ At H) as (blk & e & _ & _ & ->). exact B.
  - unfold step in H. rewrite At in H. eapply jump_book; eassumption.
  - destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate)) as (_ & out & od & I & D & N).
    destruct (inst_next_next _ _ _ _ _ _ _ N) as [(e & ls & t & Eq & ->)|(g & args & pd & fr & Eq & Frame & ->)];
      destruct (SelectLifetime.checked _ _ _ _ _ _ D) as [F|[(env & F)|(o & F)]]; rewrite F in Eq; try discriminate.
    + rewrite Eq in I. rewrite (inst_step_locals _ _ _ _ _ _ _ I). eapply append_book; [exact B|].
      exact (heap_step _ _ _ _ _ _ _ Free I (empty_rows _ _ _ B)).
    + injection Eq as _ <- <-. exact B.
    + exact (enter_book _ _ _ _ _ _ B Frame).
Qed.

(** Each callee uses the ordinary deallocator. No hypothesis on the
    choice of allocation addresses enters the induction. *)
Definition environments (L : links) := forall ge n dst f, L ge n = Some (dst,f) ->
  ge_free dst = free_res /\ LocatedMemory.canonical_environment dst.

Definition preserves (E : OpenIR.effect) := forall ge s xs m o t,
  E ge s xs m o t -> LocatedMemory.canonical_memory m -> freed_empty (m_regions m) ->
  LocatedMemory.canonical_memory t /\ book m t [].

Lemma leaves_roots extra : preserves (E_roots extra).
Proof.
  intros ge s xs m o t Safe _ Empty. destruct (library_rows_roots extra _ _ _ _ _ _ Safe) as [[Old New] P].
  destruct Safe as (born & u & src & wr & rel & ys & Grow & _ & _ & Local & Bytes & _).
  split; [exact Bytes|]. constructor; [assumption| | |].
  - assert (Eu : freed_empty (m_regions u)).
    { clear -Grow Empty. induction Grow; auto. apply IHGrow. intros b0 r At. cbn [allocated m_regions object_region r_id] in At.
      destruct (oid_eqb (new_id m b) b0); [injection At as <-; discriminate|].
      rewrite lookup_retire in At. destruct (object_region b0 (m_regions m)) as [z|] eqn:F; [|discriminate]. injection At as <-.
      unfold retire. destruct (victim _ _ _); [cbn [r_end]; unfold r_base; now rewrite (proj1 (lookup_id _ _ _ F))|exact (Empty _ _ F)]. }
    intros b r At. destruct (proj1 (local_effect_kept _ _ _ _ _ _ Local) _ _ At) as (z & Z & [->|(_ & ->)]);
      [now apply Eu|reflexivity].
  - intros b r At K. split; [auto|intros (? & [] & _)].
  - intros b r A Z. destruct (New _ _ A Z); auto.
Qed.

Lemma leaves : preserves E_safe.
Proof. exact (leaves_roots []). Qed.

Lemma path_book E ge m c d : preserves E -> ge_free ge = free_res -> LocatedMemory.canonical_environment ge ->
  open_reachable E ge c d -> LocatedMemory.canonical_memory (c_mem c) /\ book m (c_mem c) (frames c) ->
  LocatedMemory.canonical_memory (c_mem d) /\ book m (c_mem d) (frames d).
Proof.
  intros Sub Free Env Path. induction Path; auto. intros [Bytes B]. destruct H as [a b S|a s xs o t e Site Args Eff Bind].
  - split; [eapply LocatedMemory.memory_step|eapply core_book]; eassumption.
  - destruct (Sub _ _ _ _ _ _ Eff Bytes (empty_rows _ _ _ B)) as [After Q].
    exact (conj After (append_book _ _ _ _ B Q)).
Qed.

Section PrivateRoots.
Variable extra : list Values.ptr.
Theorem nested_roots L n : environments L -> preserves (E_n_roots extra L n).
Proof.
  intro Links. induction n; intros ge s xs m o t Eff Bytes Empty.
  - exact (leaves_roots extra ge s xs m o t (proj2 Eff) Bytes Empty).
  - change (extend_roots extra L (E_n_roots extra L n) ge s xs m o t) in Eff. unfold extend_roots in Eff.
    destruct (L ge (site_name s)) as [[dst f]|] eqn:Found; [|exact (leaves_roots extra _ _ _ _ _ _ Eff Bytes Empty)].
    destruct (Links _ _ _ _ Found) as [Free Env].
    destruct Eff as (_ & _ & ys & words & fr & fuel & ir & raw & _ & Frame & _ & Path & Stack & _ & Clean & _).
    assert (B : book m m [fr_locals fr]).
    { eapply (enter_book m m [] f (ys,xs) fr); [apply begin_book; [exact Empty|intros b (? & [] & _)]|exact Frame]. }
    destruct (path_book _ _ m _ _ IHn Free Env Path (conj Bytes B)) as [Last Q].
    unfold frames in Q. rewrite Stack in Q. split.
    + exact (LocatedMemory.invalidate_memory _ _ _ Last Clean).
    + exact (leave_book _ _ _ _ _ Q Clean).
Qed.

Theorem E_n_boundary_roots L n ge s xs m o t : environments L -> E_n_roots extra L n ge s xs m o t ->
  LocatedMemory.canonical_memory m -> freed_empty (m_regions m) -> objects_fit (m_regions t) ->
  (exists ys, result_packet (site_result s) o ys) -> boundary s m o t.
Proof.
  intros Env Eff Bytes Empty Fit Packet. destruct (nested_roots L n Env _ _ _ _ _ _ Eff Bytes Empty) as [B Q].
  constructor; [assumption|assumption|exact (conj Fit (empty_rows _ _ _ Q))|exact (kept_ids _ _ _ Q)|now apply close_book].
Qed.

Theorem E_link_boundary_roots L ge s xs m o t : environments L -> E_link_roots extra L ge s xs m o t ->
  LocatedMemory.canonical_memory m -> freed_empty (m_regions m) -> objects_fit (m_regions t) ->
  (exists ys, result_packet (site_result s) o ys) -> boundary s m o t.
Proof. intros Env [n Eff]. exact (E_n_boundary_roots _ _ _ _ _ _ _ _ Env Eff). Qed.
End PrivateRoots.
Theorem nested L n : environments L -> preserves (E_n L n).
Proof. exact (nested_roots [] L n). Qed.

Theorem E_n_boundary L n ge s xs m o t : environments L -> E_n L n ge s xs m o t ->
  LocatedMemory.canonical_memory m -> freed_empty (m_regions m) -> objects_fit (m_regions t) ->
  (exists ys, result_packet (site_result s) o ys) -> boundary s m o t.
Proof. exact (E_n_boundary_roots [] L n ge s xs m o t). Qed.

Theorem E_link_boundary L ge s xs m o t : environments L -> E_link L ge s xs m o t ->
  LocatedMemory.canonical_memory m -> freed_empty (m_regions m) -> objects_fit (m_regions t) ->
  (exists ys, result_packet (site_result s) o ys) -> boundary s m o t.
Proof. exact (E_link_boundary_roots [] L ge s xs m o t). Qed.
