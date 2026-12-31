(** A step inside a file can allocate a local or retire a whole frame.
    We follow one older object through the step, then apply the same
    argument to every object that the caller left behind. *)
From Stdlib Require Import List ZArith Bool Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate Cfg Identity ExternalCalls ExternalMachine Steps Dominance Sites Walk Invariant Evidence Single.
From Backend Require Import LocatedAllocation LocatedSharedCaps LocatedLive LocatedCuts OpenIR LinkedIR LocatedMemory LocatedResult LocatedBindings InitialCaps SelectTerms SelectCrossEdge LocalNested LocalPush LocalPath. Require Backend.LinkedExact.
From Backend Require LinkedRows InitialStep SelectLocalFrame SelectRetained Marked BufferedOrigin SelectTyped.
Import ListNotations.
From Backend Require Import SelectLocalFrame.
Local Open Scope Z_scope.
From Backend Require Import LocalWrite.
From Backend Require Import LocalContinue LocalEnter LocalJump.
From Backend Require SelectReserved.
(** We track the region and exclusive bytes of one older object. *)
Definition row b m t := forall n,
  object_region b (m_regions m) = Some (mkRegion b (Values.addr b+n) Stack Live) ->
  (forall i, 0 <= i < n -> exclusive m b (Values.addr b+i)) ->
  object_region b (m_regions t) = Some (mkRegion b (Values.addr b+n) Stack Live) /\
  forall i, 0 <= i < n -> exclusive t b (Values.addr b+i) /\ unchanged_at m t (Values.addr b+i).
(** We can select any live row from the entry guarantee. *)
Lemma one b m t : intact m t -> row b m t.
Proof. intros A n. exact (A b n (fun x => x)). Qed.
(** Fresh allocation cannot overlap a live caller object. *)
Lemma fresh_rows m q a : fresh m q a -> intact m (allocated m q a).
Proof.
  intros F b n H At Own. split; [rewrite (lookup_old _ _ _ _ _ At); unfold retire,victim; now destruct (req_kind q)|].
  intros i I. exact (old_byte _ _ _ _ _ _ F At eq_refl eq_refl (Own i I)).
Qed.
(** An update preserves the row if it leaves both its region and its bytes alone. *)
Lemma updated b m u t : intact m u -> region_step u t -> protected b u t ->
  (forall r, object_region b (m_regions m) = Some r -> r_kind r = Stack -> object_region b (m_regions t) = Some r) -> row b m t.
Proof.
  intros Old Keep Same Later n At Own. pose proof (Later _ At eq_refl) as End. split; [exact End|].
  intros i I. destruct (proj2 (one _ _ _ Old n At Own) i I) as [Ex [B A]]. split.
  - split; [exists b,(mkRegion b (Values.addr b+n) Stack Live); split; [exact End|cbn; lia]|].
    intros d r F Range. destruct (Keep _ _ F) as (s & Was & [->|[_ ->]]); [exact (proj2 Ex _ _ Was Range)|cbn in Range; lia].
  - unfold unchanged_at. rewrite <- B, <- A. exact (Same _ Ex).
Qed.
(** Binding a fresh object cannot give the callee an older identity. *)
Lemma grant ge fr m i q h a b r : object_region b (m_regions m) = Some r -> avoids b (fr_env fr) ->
  inst_step ge fr m i = Some (IFresh q h) -> fresh m q a -> intact m (snd (h a)) /\ avoids b (fst (fst (h a))).
Proof.
  intros At Env H F. destruct (inst_step_fresh_shape _ _ _ _ _ _ H) as [(d & k & al & args & -> & _)|(? & ? & -> & _)].
  - rewrite (inst_step_let _ _ _ _ _ (Alloc al) args eq_refl) in H. unfold bind_res in H. cases H; injection H as <- <-.
    match goal with X : op_res _ _ _ _ = Some (OpAlloc _ _) |- _ => unfold op_res,op_res_int in X; cases X; inversion X; subst end.
    split; [apply fresh_rows; exact F|]. apply put_away; [exact Env|]. intros p X. injection X as <-.
    split; intro Bad; try discriminate. injection Bad as Eq. rewrite <- Eq,unused_id in At. discriminate.
  - cbn [inst_step] in H. cases H. injection H as <- <-. exact (conj (fresh_rows _ _ _ F) Env).
Qed.
Section Image.
Context {count:nat} (files:Fin.t count -> file).
(** The next instruction can change bindings and memory while keeping this object inaccessible. *)
Lemma step_one ge c d m0 base r : valid (ge_module ge) = Some true -> ge_free ge = free_res ->
  state files ge m0 c -> step_rel ge c d -> object_region base (m_regions m0) = Some r -> r_kind r = Stack -> r_life r = Live ->
  row base m0 (c_mem d) /\ separate base d.
Proof.
  intros V Free (Mem & G & Form & Safe & Book & Old & Sep) Step Orig Kind Live.
  pose proof (LinkedRows.core_book _ _ _ _ Free Book Step) as New.
  assert (N : r_kind r <> Heap) by congruence.
  destruct (LinkedRows.untouched _ _ _ Book base r Orig (or_introl N)) as [Row No].
  pose proof (proj1 (LinkedRows.untouched _ _ _ New base r Orig (or_introl N))) as Last.
  pose proof (Marked.clean_step LocalNested.clear _ _ _ V ltac:(unfold Marked.deallocator; now rewrite Free) Mem (fun _ => I) Form Safe Step) as After.
  pose proof (proj1 (proj1 (proj2 (proj1 After)))) as NextEnv.
  pose proof (Sep base r Orig Kind Live) as Apart. destruct Apart as [Avoid Saved].
  destruct Form as (_ & M & B & D & R & Pr). pose proof (proj1 (proj1 Safe)) as Src. apply initial in Src.
  pose proof (proj1 (proj1 (proj2 (proj1 Safe)))) as Env.
  assert (FreshID : forall a, new_id (c_mem c) a <> base) by (intros a Eq; rewrite <- Eq,unused_id in Row; discriminate).
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d]; unfold step in H; rewrite At in H;
      destruct xs as [|x xs]; try discriminate; try (destruct (negb _); try discriminate).
    + injection H as <-. split; [exact (one _ _ _ Old)|]. split; [|exact Saved]. apply put_away; [exact Avoid|]. intros p X. injection X as <-. split; discriminate.
    + injection H as <- <-. split.
      * apply one. eapply compose; [exact Old|exact (SelectReserved.promote_rows hidden _ (x::xs) a (fun _ => Fresh))].
      * split; [|exact Saved]. apply put_away; [exact Avoid|]. intros p X. injection X as <-. split; intro Bad; try discriminate. injection Bad as Eq. exact (FreshID _ Eq).
  - inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d].
    + destruct (step_enter _ _ _ _ _ At H) as (blk & e & Found & Phis & ->).
      split; [exact (one _ _ _ Old)|]. split; [exact (phi _ _ _ _ _ _ _ Avoid Src (ex_intro _ r (conj Row Kind)) Phis)|exact Saved].
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d]; unfold step in H; rewrite At in H.
    + destruct (row_jump base r c m0 Row Kind Old Book (conj Avoid Saved) _ _ _ _ _ _ V M R Safe H) as [A Q]. exact (conj (one _ _ _ A) Q).
    + exfalso. exact (jump_step_not_fresh _ _ _ _ _ _ H).
  - set (f := fr_fn (c_frame c)) in *. assert (Here : exists b, In b (fn_blocks f) /\ In i (b_insts b)).
    { inversion R as [| |b k ins F Reach K Bound S]; subst.
      exists b. split; [exact (proj1 (find_block_in _ _ _ F))|].
      exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))). }
    destruct Here as (b & Block & InI).
    pose proof (proj1 (proj2 (block_checks _ _ _ V M Block))) as U.
    apply forallb_forall with (x:=i) in U; auto.
    assert (Defs : incl (inst_temp_defs i) (temp_defs f)).
    { intros z Z. apply in_or_app. right. apply in_flat_map. exists b. split; auto.
      apply in_or_app. right. apply in_flat_map. exists i. auto. }
    inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & NextStep); pose proof (continued _ _ _ _ _ _ Doom) as Cases.
    + destruct (inst_next_next _ _ _ _ _ _ _ NextStep) as [(e & ls & m & E & ->)|(g & ys & pd & callee & E & Frame & ->)].
      * destruct (LocalEnter.deferred _ _ _ _ _ _ _ _ _ _ Doom Avoid Src (ex_intro _ r (conj Row Kind)) E) as [->|[Away ->]].
        2: { exact (conj (one _ _ _ Old) (conj Away Saved)). }
        assert (NotHere : ~ In (Some base) (map snd (fr_locals (c_frame c)))) by
          (intro I; apply No; exists (fr_locals (c_frame c)); split; [now left|exact I]).
        destruct (stores ge (c_frame c) (c_mem c) i e ls m base r V M Free Kind Row NotHere Src Avoid Defs U X NextEnv Last) as [Kept Away].
        split; [|exact (conj Away Saved)].
        assert (FK : free_keeps (ge_free ge)).
        { rewrite Free. intros x u z t Hf. split; [apply lifetime_region_step; eapply free_res_lifetime; exact Hf|].
          intros i0 _. destruct (free_res_retention _ _ _ _ Hf) as [-> ->]. auto. }
        eapply updated; [exact Old|exact (proj1 (inst_step_kept _ _ _ _ _ _ _ FK X))|exact Kept|].
        intros r0 A K. replace r0 with r by congruence. exact Last.
      * destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
        pose proof (proj1 (restrictions _ _ V M)) as Proofs. apply andb_true_iff in Proofs as [_ Proofs].
        apply forallb_forall with (x:=b) in Proofs; auto. apply andb_true_iff in Proofs as [_ Proofs].
        apply forallb_forall with (x:=i) in Proofs; auto.
        assert (Pass : Marked.passable i) by (destruct i; try exact I; now apply andb_true_iff in Proofs as [_ Proofs]).
        split; [exact (one _ _ _ Old)|]. split; [exact (LocalEnter.enter _ _ _ _ _ _ _ _ _ _ V M Env Pass U X Frame Row Kind)|constructor; assumption].
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ NextStep) as (h & E & Eq).
      destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
      pose proof (grant _ _ _ _ _ _ _ _ _ Row Avoid X Fresh) as W. rewrite Eq. destruct (h a) as [[e ls] m].
      destruct W as [Rows Away]. exact (conj (one _ _ _ (compose _ _ _ Old Rows)) (conj Away Saved)).
Qed.
(** We apply the single-object argument to every live stack row at entry. *)
Theorem core : core_case files.
Proof.
  intros ge c d m V Free _ State Step. pose proof (step_one ge c d m) as One. split.
  - intros b n _ At. exact (proj1 (One b _ V Free State Step At eq_refl eq_refl) n At).
  - intros b r At K L. exact (proj2 (One b r V Free State Step At K L)).
Qed.
End Image.
