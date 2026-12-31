(** A [[flight]] changes an address but can copy its [[capability]] from
    a parameter. The allocator can then give both pointers one [[root]]
    slot. We track the copy through the IR run so that later writes to
    the slot preserve the capability of either pointer. *)

From Stdlib Require Import List Bool ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics Machine
  Validate Dominance Sites Walk Steps Invariant Single.
From Backend Require Import Plan FrameSlots Fuse Abi Layout Regs Amd64SharedLowers
  Amd64AllocatedOffsets Amd64AllocatedOverlap Amd64Survives Amd64StaticUsesLines
  Amd64EmitPools Located LocatedAllocation
  LocatedLive LocatedNeed LocatedCuts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A route puts its results in scope even if the program never reads them. *)
Lemma route_ready md f D pt dst ds : valid md = Some true -> In (IFunc f) md ->
  ready f D pt -> route f pt dst ds -> ready f (extend D ds) dst.
Proof.
  intros V M R Path. destruct Path; inversion R as [xs' a bs A Va Params|l' p Reach S Inp|
    a k ins B Reach K Bound S]; subst.
  - eapply at_start; [exact V|exact M|exact A| |]; unfold extend; simpl; auto.
  - match goal with H : find_block _ _ = Some b |- _ =>
      destruct (find_block_in _ _ _ H) as [_ L]; subst l;
      eapply exec_ready with (k:=0%nat); eauto; [lia|];
      exact (advance _ _ _ (-1) _ _ V M H S (or_introl (conj eq_refl eq_refl))) end.
  - destruct (skipn_cons _ _ _ _ _ K) as (Nth & Skip & Bound').
    eapply exec_ready with (k:=Datatypes.S k); eauto. rewrite Nat2Z.inj_succ, <- Z.add_1_r.
    apply (advance _ _ _ _ _ _ V M B S). right. eauto.
  - rewrite (skipn_nil_length _ _ _ K Bound) in S. eapply cross; eauto using target_succ.
    destruct S as [Va Dom]. split; intros; left; eauto.
Qed.

Lemma cursor_variadic f E l d args rest j :
  ready f E (Exec l (Let d P VaArgs args :: rest) j) -> variadic_func f = true.
Proof.
  intros R. inversion R as [| |b k ins B Reach K Bound S]; subst.
  apply orb_true_iff. right. apply existsb_exists. exists b.
  split; [exact (proj1 (find_block_in _ _ _ B))|]. apply existsb_exists.
  eexists. split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|reflexivity].
Qed.

(** Following a demand backwards never crosses a definition of the demanded name. *)
Lemma needed_ready md f pt n : valid md = Some true -> In (IFunc f) md ->
  plain_function f = true -> needed f pt n -> forall D, ready f D pt -> D n.
Proof.
  intros V M P Need. induction Need; intros E R.
  - eapply operands; eauto.
  - inversion R as [|? ? _ _ Inputs|]; subst. exact (Inputs b H p d k pairs n eq_refl H0 H1).
  - pose proof (cursor_variadic _ _ _ _ _ _ _ R) as Va.
    inversion R as [| |b k ins B Reach K Bound S]; subst. exact (proj1 S Va).
  - destruct (IHNeed _ (route_ready _ _ _ _ _ _ V M R H0)); tauto.
Qed.

Definition same_cap e n d := exists a b c,
  lookup n e = Some (WPtr (mkPtr a c)) /\ lookup d e = Some (WPtr (mkPtr b c)).

Definition copies f d q := definitions_of f q = [(q,DParam)] /\
  exists op args, definitions_of f d = [(d,DInst (Flight d op args (LowerOf (Tmp q))))].

Lemma only_def f n x y : definitions_of f n = [(n,x)] -> In (n,y) (all_defs f) -> y = x.
Proof.
  intros Only I. assert (In (n,y) (definitions_of f n)) as H.
  { apply filter_In. split; [exact I|apply term_eqb_refl]. }
  rewrite Only in H. destruct H as [E|[]]. congruence.
Qed.

(** The environment contains the result only after the flight succeeds.
    In particular, a nonpointer argument cannot supply a capability. *)
Lemma flight_copy ge fr m d op args q e ls m' : d <> q ->
  inst_step ge fr m (Flight d op args (LowerOf (Tmp q))) = Some (IContinue e ls m') ->
  same_cap e d q.
Proof.
  intros Ne H. cbn [inst_step flight_cap value_x] in H.
  destruct (map_option _ _) as [xs|]; [|discriminate].
  destruct (alu _ _ _) as [[a| |]|]; try discriminate;
    destruct (lookup q (fr_env fr)) as [[|[b cap0]|]|] eqn:Q; try discriminate.
  injection H as <- _ _. exists a,b,cap0. rewrite (lookup_put_ne _ q) by congruence.
  rewrite lookup_put, name_eqb_refl. auto.
Qed.

(** A failed lookahead check can still bind its result. It cannot bind
    a flight result or start a call or an allocation. *)
Lemma continued ge fr m i out od : doomed_result ge fr m i out = Some od ->
  fst od = out \/ (exists o, fst od = IStop o) \/
  exists d k op args x, i = Let d k op args /\
    fst od = IContinue (put d x (fr_env fr)) (fr_locals fr) m.
Proof.
  intro H. destruct (ahead_inst i) eqn:A.
  - destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
    destruct args as [|v [|w args]]; try discriminate.
    unfold doomed_result in H. destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left).
    + destruct why; try (injection H as <-; now left).
      destruct (value_x _ _ _ _) eqn:X; [|discriminate]. injection H as <-. right. right.
      do 5 eexists. split; reflexivity.
    + destruct (fr_doomed fr), why; injection H as <-; right; left; eexists; reflexivity.
  - rewrite (doomed_result_other _ _ _ _ _ A) in H.
    destruct out; try (injection H as <-; now left).
    destruct o; try (injection H as <-; now left).
    destruct (fr_doomed fr), why; injection H as <-; right; left; eexists; reflexivity.
Qed.

Definition history f (D : name -> Prop) e := forall d q, copies f d q -> D d -> same_cap e d q.

(** Only the flight can write its result, and no instruction can
    overwrite its donor. All other instructions preserve both bindings. *)
Lemma history_inst f D ge fr m i e : history f D (fr_env fr) ->
  (exists b, In b (fn_blocks f) /\ In i (b_insts b)) ->
  (forall n, ~ In n (map fst (inst_temp_defs i)) -> lookup n e = lookup n (fr_env fr)) ->
  (forall d op args q, i = Flight d op args (LowerOf (Tmp q)) ->
    exists ls m', inst_step ge fr m i = Some (IContinue e ls m')) ->
  history f (extend D (map fst (inst_temp_defs i))) e.
Proof.
  intros Old (b & B & I) Keep Run d q Copy Live.
  destruct Copy as [Q (op & args & F)].
  assert (Here : forall n, In n (map fst (inst_temp_defs i)) -> In (n,DInst i) (all_defs f)).
  { intros n N. apply in_map_iff in N as (p & <- & P). apply in_or_app. right.
    apply in_flat_map. exists b. split; auto. apply in_or_app. right. apply in_flat_map.
    exists i. split; auto. apply in_map_iff. exists p. auto. }
  assert (NotQ : ~ In q (map fst (inst_temp_defs i))) by
    (intro N; pose proof (only_def _ _ _ _ Q (Here _ N)); discriminate).
  assert (Dec : forall a b : name, {a = b} + {a <> b}).
  { intros a z. destruct (name_eqb a z) eqn:E; [left; now apply name_eqb_true|right; now apply name_eqb_false]. }
  destruct (in_dec Dec d (map fst (inst_temp_defs i))) as [N|N].
  - pose proof (only_def _ _ _ _ F (Here _ N)) as E. injection E as ->.
    destruct (Run _ _ _ _ eq_refl) as (ls & m' & H). eapply flight_copy; [congruence|exact H].
  - unfold same_cap. rewrite Keep, (Keep q) by auto. apply Old; [split; eauto|destruct Live; tauto].
Qed.

(** A suspended frame already points past the call. We record what
    holds there once the return binds its results, for every outcome
    that the caller accepts. *)
Definition active_history md f pt e := In (IFunc f) md /\
  exists D, ready f D pt /\ history f D e.

Definition resumes md (fp : Semantics.frame * pending) :=
  let fr := fst fp in forall o e, returned_env (pd_res (snd fp)) o (fr_env fr) = Some e ->
    active_history md (fr_fn fr) (fr_at fr) e.

Definition tracked md c := Forall (resumes md) (c_callers c) /\
  active_history md (fr_fn (c_frame c)) (fr_at (c_frame c)) (fr_env (c_frame c)).

(** Neither a parameter nor the hidden argument snapshot can be a
    flight result. Thus no copy needs a witness before the first block. *)
Lemma initial_history md g e : valid md = Some true -> In (IFunc g) md ->
  history g (fun n => In n (map snd (fn_params g)) \/ n = va_snapshot) e.
Proof.
  intros V M d q [_ (op & args & Only)] [N| ->].
  - apply in_map_iff in N as (p & <- & I).
    assert (In (snd p,DParam) (all_defs g)) as A by
      (apply in_or_app; left; apply in_map_iff; exists p; auto).
    pose proof (only_def _ _ _ _ Only A). discriminate.
  - assert (In (va_snapshot,DInst (Flight va_snapshot op args (LowerOf (Tmp q))))
        (definitions_of g va_snapshot)) as A by (rewrite Only; now left).
    unfold definitions_of in A. apply filter_In in A as [A _].
    apply in_app_iff in A as [A|A].
    + apply in_map_iff in A as (p & E & _). discriminate.
    + apply in_flat_map in A as (b & B & A). apply in_app_iff in A as [A|A].
      * apply in_map_iff in A as ([x k ps] & E & _). discriminate.
      * apply in_flat_map in A as (i & I & A). apply in_map_iff in A as ([x k] & E & X).
        injection E as -> _. assert (In (va_snapshot,k) (temp_defs g)) as T.
        { apply in_or_app. right. apply in_flat_map. exists b. split; auto. apply in_or_app.
          right. apply in_flat_map. eauto. }
        discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V M T).
Qed.

Lemma entry_history md g xs fr : valid md = Some true -> plain_module md ->
  In (IFunc g) md -> packet_frame g xs = Some fr -> active_history md (fr_fn fr) (fr_at fr) (fr_env fr).
Proof.
  intros V Plain M Frame. destruct xs as [xs packet]. unfold packet_frame in Frame. destruct (Nat.ltb _ _); [discriminate|].
  destruct (fn_blocks g) as [|b bs] eqn:B; [discriminate|]. injection Frame as <-.
  cbn [fr_fn fr_at]. split; [exact M|]. eexists. split; [|exact (initial_history _ _ _ V M)].
  destruct (variadic_func g) eqn:Va; [eapply snapshot_ready|eapply at_start];
    eauto; intros; left; now apply in_map.
Qed.

Lemma track_step md ge c c' : valid md = Some true -> plain_module md -> ge_module ge = md ->
  step_rel ge c c' -> tracked md c -> tracked md c'.
Proof.
  intros V PlainModule Module Step (Stack & M & D & R & Old).
  pose proof (PlainModule _ M) as P. set (f := fr_fn (c_frame c)) in *.
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c'].
    1: destruct (step_snapshot _ _ _ _ _ At H) as (Callers & Fn & _ & _ & Next).
    2: destruct (step_snapshot_fresh _ _ _ _ _ _ At H base) as (Callers & Fn & _ & _ & Next).
    all: unfold tracked; rewrite Callers, Next, Fn; split; [exact Stack|]; split; [exact M|];
      eexists; split; [|exact (initial_history _ _ _ V M)]; inversion R; subst;
      eapply at_start; eauto; intros; left; now apply in_map.
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c'].
    + destruct (step_enter _ _ _ _ _ At H) as (b & e & B & Phis & ->).
      split; [exact Stack|]. split; [exact M|]. exists (extend D (map phi_name (b_phis b))).
      split; [exact (route_ready _ _ _ _ _ _ V M R (header _ _ _ _ B))|].
      assert (Other : forall n x, definitions_of f n = [(n,x)] ->
        (forall ph, DPhi ph <> x) -> ~ In n (map phi_name (b_phis b))).
      { intros n x Only Not N. apply in_map_iff in N as ([a k ps] & <- & Ph).
        apply (Not (Phi a k ps)). apply (only_def _ _ _ _ Only). apply in_or_app. right.
        apply in_flat_map. exists b. split; [exact (proj1 (find_block_in _ _ _ B))|].
        apply in_or_app. left. apply in_map_iff. exists (Phi a k ps). auto. }
      intros d q Copy Live. pose proof Copy as [Q (op & args & F)].
      pose proof (Other _ _ F ltac:(discriminate)) as N. unfold same_cap. cbn [c_frame fr_env].
      rewrite (phis_env_other _ _ _ _ _ _ Phis N), (phis_env_other _ _ _ _ _ _ Phis (Other _ _ Q ltac:(discriminate))).
      apply Old; [exact Copy|destruct Live; tauto].
    + exact (False_rect _ (step_enter_fresh _ _ _ _ _ _ At H)).
  - inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c']; unfold step in H; rewrite At in H.
    + destruct (InterpSingle.I.jump_step_next _ _ _ _ _ H) as [(t & T & ->)|(_ & o & Ret)].
      * split; [exact Stack|]. split; [exact M|]. exists (extend D []).
        split; [exact (route_ready _ _ _ _ _ _ V M R (branch _ _ _ _ (InterpSingle.I.taken_target_in _ _ _ _ T)))|].
        intros d q Copy [N|[]]. exact (Old _ _ Copy N).
      * destruct (return_step_env _ _ _ Ret) as (caller & pd & cs & out & e & S & Bind & ->).
        rewrite S in Stack. inversion Stack as [|fp tail Resume Rest]. split; [exact Rest|exact (Resume _ _ Bind)].
    + exfalso. exact (jump_step_not_fresh _ _ _ _ _ _ H).
  - pose proof (route_ready _ _ _ _ _ _ V M R (instr f l i rest j)) as NextR.
    assert (Here : exists b, In b (fn_blocks f) /\ In i (b_insts b)).
    { inversion R as [| |b k ins B Reach K Bound S]; subst.
      exists b. split; [exact (proj1 (find_block_in _ _ _ B))|].
      exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))). }
    inversion Step as [u v H|u q k base H Fresh]; subst u; [subst v|subst c'];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & NextStep);
      pose proof (continued _ _ _ _ _ _ Doom) as Cases.
    + destruct (inst_next_next _ _ _ _ _ _ _ NextStep) as [(e & ls & m & E & ->)|(g & ys & pd & callee & E & Frame & ->)].
      * split; [exact Stack|]. split; [exact M|]. eexists. split; [exact NextR|].
        eapply (history_inst _ _ ge _ (c_mem c) _ _ Old Here).
        -- destruct Cases as [<-|[(o & Bad)|(d & k & op & args & x & -> & Put)]]; try congruence.
           ++ rewrite E in X. eapply inst_step_env; eauto.
           ++ rewrite E in Put. injection Put as -> _ _. intros n N. exact (lookup_put_not _ _ _ _ [] _ N).
        -- intros d op args q ->. destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & Bad & _)]]; try congruence.
           rewrite E in X. eauto.
      * destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence.
        rewrite E in X. split.
        -- constructor; [|exact Stack]. intros o e Bind. split; [exact M|]. eexists. split; [exact NextR|].
           eapply (history_inst _ _ ge _ (c_mem c) _ _ Old Here);
             destruct (inst_step_call_pending _ _ _ _ _ _ _ X) as [(cl & args & ->)|(cl & args & ->)];
             try solve [intros; discriminate].
           all: rewrite ?call_defs, ?raw_call_defs; intros n N; exact (returned_env_other _ _ _ _ _ Bind N).
        -- eapply entry_history; [exact V|exact PlainModule| |exact Frame].
           rewrite <- Module. exact (proj1 (inst_step_call_shape _ _ _ _ _ _ _ X)).
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ NextStep) as (h & E & Eq).
      destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence.
      rewrite E in X. pose proof (inst_step_fresh_env _ _ _ _ _ _ X base) as Keep.
      rewrite Eq. destruct (h base) as [[e ls] m]. split; [exact Stack|]. split; [exact M|].
      eexists. split; [exact NextR|]. eapply (history_inst _ _ ge _ (c_mem c) _ _ Old Here Keep).
      destruct (inst_step_fresh_shape _ _ _ _ _ _ X) as [(? & ? & ? & ? & -> & _)|(? & ? & -> & _)]; discriminate.
Qed.

(** Each run starts with an empty stack. Every call starts a new
    history and every return restores the suspended caller's history. *)
Theorem seen_history md f pt e : valid md = Some true -> plain_module md -> seen md f pt e ->
  exists D, ready f D pt /\ history f D e.
Proof.
  intros V Plain (ge & g & xs & fr & m & fuel & c & Module & M & Frame & Run & <- & <- & <-).
  assert (Start : tracked md (mkConfig fr [] m fuel)).
  { split; [constructor|exact (entry_history _ _ (xs,xs) _ V Plain M Frame)]. }
  assert (End : tracked md c).
  { clear Frame. induction Run; eauto using track_step. }
  exact (proj2 (proj2 End)).
Qed.

(** The suffix at the destination determines how far execution has
    advanced. Even a dead result belongs to the scope at that point. *)
Lemma written_ready f D E pt dst ds d : plain_function f = true ->
  ready f D pt -> route f pt dst ds -> In d ds -> ready f E dst -> E d.
Proof.
  intros P R Path Def Next. destruct Path; [| | |contradiction].
  - destruct Def as [<-|[]]. inversion R as [xs' a bs A Va Params| |].
    inversion Next as [|l' p Reach S Inp|]. exact (proj1 S Va).
  - inversion Next as [| |a k ins B Reach K Bound S]; subst.
    assert (a = b) by congruence. subst a.
    destruct (phi_defs_here _ _ (proj1 (find_block_in _ _ _ B)) _ Def) as (x & X).
    eapply (proj2 S); [exact X|]. cbn [site_dominates]. rewrite name_eqb_refl. apply Z.ltb_lt. lia.
  - inversion R as [| |b k ins B Reach K Bound S]; subst.
    inversion Next as [| |a h tail A Reach' L Bound' T]; subst.
    assert (a = b) by congruence. subst a.
    destruct (inst_defs_here _ _ _ _ (proj1 (find_block_in _ _ _ B))
      (proj1 (skipn_cons _ _ _ _ _ K)) _ Def) as (x & X).
    eapply (proj2 T); [exact X|]. cbn [site_dominates]. rewrite name_eqb_refl. apply Z.ltb_lt.
    apply (f_equal (@length inst)) in K. cbn in K. rewrite !length_skipn in K. lia.
Qed.

Definition related f n d := copies f n d \/ copies f d n \/ exists q, copies f n q /\ copies f d q.

(** Two sibling flights can compute unrelated addresses. Looking up
    their common parameter fixes the capability of both results. *)
Theorem flight_history md f dst n d e : valid md = Some true -> plain_module md ->
  In (IFunc f) md -> coexist f dst n d -> seen md f dst e -> related f n d -> same_cap e n d.
Proof.
  intros V Plain M (D & pt & ds & R & Path & Need & _ & Def) Seen Rel.
  destruct (seen_history _ _ _ _ V Plain Seen) as (E & Next & H).
  pose proof (needed_ready _ _ _ _ V M (Plain _ M) Need E Next) as N.
  pose proof (written_ready _ _ _ _ _ _ _ (Plain _ M) R Path Def Next) as W.
  destruct Rel as [A|[A|(q & A & B)]].
  - exact (H _ _ A N).
  - destruct (H _ _ A W) as (a & b & c & X & Y). exists b,a,c. auto.
  - destruct (H _ _ A N) as (a & b & c & X & Y), (H _ _ B W) as (u & v & w & U & V').
    exists a,u,c. split; congruence.
Qed.

(** ## From offsets to donors

    Before sharing, every alias for a pointer's lower has a matching
    alias for its address. Sharing redirects only the lower, and only
    to a slot that previously had one user. *)

Lemma lower_pair sy f pl n src : lower_function sy f = Some pl ->
  In (KLower (KTmp n),src) (fr_aliases (pl_frame pl)) ->
  exists i, src = KLower (KStorage PoolPointer i) /\
    In (KTmp n,KStorage PoolPointer i) (fr_aliases (pl_frame pl)).
Proof.
  unfold lower_function, Abi.frame_of. intro Lower.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Storage in Lower; [|discriminate].
  destruct (all_some _ _) in Lower; [|discriminate]. destruct (public_object _) in Lower; [|discriminate].
  injection Lower as <-. cbn [pl_frame fr_aliases]. unfold temp_storage in Storage.
  destruct (setjmp_sites _) in Storage.
  - destruct (temp_slots _ _ _) as [sl|] in Storage; [|discriminate]. injection Storage as <- <- <-.
    intro H. apply in_flat_map in H as ([m [pool i]] & I & Pair).
    destruct pool; cbn [fst snd In] in Pair; try solve [intuition discriminate].
    exists i. split; [intuition congruence|]. apply in_flat_map. exists (m,(PoolPointer,i)).
    split; [exact I|]. left. cbn [fst]. intuition congruence.
  - destruct (_ || _) in Storage; [discriminate|]. injection Storage as <- <- <-. contradiction.
Qed.

Lemma sole_user als src a b : alias_users als src = 1%nat ->
  In (a,src) als -> In (b,src) als -> a = b.
Proof.
  unfold alias_users. set (users := filter (fun a => key_eqb (snd a) src) als).
  assert (Keep : forall k, In (k,src) als -> In (k,src) users).
  { intros k I. apply filter_In. split; [exact I|apply term_eqb_refl]. }
  intros One A B. apply Keep in A, B. destruct users as [|x [|y ys]]; try discriminate.
  destruct A as [E|[]], B as [F|[]]. congruence.
Qed.

Lemma origin f pl n src : In (KLower (KTmp n),src) (fr_aliases (pl_frame (entry_plan f pl))) ->
  let als := fr_aliases (pl_frame pl) in
  In (KLower (KTmp n),src) als \/ exists q,
    In (KLower (KTmp q),src) als /\ alias_users als src = 1%nat /\ copies f n q.
Proof.
  intros H als.
  assert (Dec : forall a b : key, {a = b} + {a <> b}).
  { intros a b. destruct (key_eqb a b) eqn:E.
    - left. now apply RegsProof.key_term_inj, term_eqb_eq.
    - right. intros ->. unfold key_eqb in E. rewrite term_eqb_refl in E. discriminate. }
  assert (Pair : forall a b : key * key, {a = b} + {a <> b}) by (decide equality).
  destruct (in_dec Pair (KLower (KTmp n),src) als) as [I|Not]; [now left|].
  destruct (redirected_root _ _ _ _ H Not) as (q & op & args & Found & One & Q & F).
  right. exists q. split; [|split; [exact One|split; eauto]].
  unfold alias_of in Found. destruct (find _ _) as [[a b]|] eqn:Search in Found; [|discriminate].
  injection Found as <-. apply find_some in Search as [I Eq].
  unfold key_eqb in Eq. apply term_eqb_eq, RegsProof.key_term_inj in Eq. cbn in Eq. now subst a.
Qed.

Definition pooled pl n d := exists i,
  In (KTmp n,KStorage PoolPointer i) (fr_aliases (pl_frame pl)) /\
  In (KTmp d,KStorage PoolPointer i) (fr_aliases (pl_frame pl)).

(** If neither lower moved, the two addresses already shared a pool
    index. Otherwise the old owner identifies the donor uniquely. *)
Lemma classify_sources sy f pl n d src : lower_function sy f = Some pl -> n <> d ->
  let als := fr_aliases (pl_frame (entry_plan f pl)) in
  offset_source als (KLower (KTmp n)) src -> offset_source als (KLower (KTmp d)) src ->
  pooled pl n d \/ related f n d.
Proof.
  intros Lower Ne als A B.
  assert (Shape : forall x, In (KLower (KTmp x),src) als -> exists i, src = KLower (KStorage PoolPointer i)).
  { intros x I. destruct (origin _ _ _ _ I) as [Old|(q & Old & _)];
      destruct (lower_pair _ _ _ _ _ Lower Old) as (i & E & _); eauto. }
  destruct A as [A|A], B as [B|B]; [congruence|destruct (Shape _ B); congruence|destruct (Shape _ A); congruence|].
  destruct (origin _ _ _ _ A) as [N|(q & N & One & Q)],
    (origin _ _ _ _ B) as [D|(p & D & Single & P)].
  - destruct (lower_pair _ _ _ _ _ Lower N) as (i & E & X),
      (lower_pair _ _ _ _ _ Lower D) as (j & F & Y).
    left. exists i. split; congruence.
  - pose proof (sole_user _ _ _ _ Single N D) as Eq. injection Eq as <-. right. right. now left.
  - pose proof (sole_user _ _ _ _ One N D) as Eq. injection Eq as ->. right. now left.
  - pose proof (sole_user _ _ _ _ One N D) as Eq. injection Eq as <-. right. right. right. now exists q.
Qed.

Lemma lower_slot_home f pl rc n off : pm_lower (allocated_placement f pl rc) n = HSlot off ->
  has_home (function_temps f) (materialized f (allocated_blocks pl)) n = true /\
  slot (rc_cx rc) (KLower (KTmp n)) = Some off.
Proof.
  cbn [allocated_placement pm_lower]. unfold lower_home.
  destruct (has_home _ _ _); [|discriminate]. destruct (slot _ _); [|discriminate].
  intro Eq. injection Eq as ->. now split.
Qed.

Theorem classify_slots md f pl rc n d off : valid md = Some true -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  n <> d -> pm_lower (allocated_placement f pl rc) n = HSlot off ->
  pm_lower (allocated_placement f pl rc) d = HSlot off -> pooled pl n d \/ related f n d.
Proof.
  intros V M L C Ne N D. apply lower_slot_home in N as [_ N], D as [_ D].
  unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] names] count].
  destruct (function_registers _ _ _ _ _) as [rm|] in C; [|discriminate]. injection C as <-.
  destruct (allocated_offset_source _ (rev' names) cm rm _ _ _ (entry_locals _ _ _ _ V M L) N D)
    as (src & A & B). exact (classify_sources _ _ _ _ _ _ L Ne A B).
Qed.

(** The flight pass leaves address aliases alone. The ordinary spill
    theorem therefore rules out a common pool index for overlapping ranges. *)
Lemma pooled_apart sy f pl n d x : lower_function sy f = Some pl ->
  overlap f x (fun a => a = n \/ a = d) -> pooled pl n d -> n = d.
Proof.
  intros L O (i & N & D).
  assert (Keep : forall a, In (KTmp a,KStorage PoolPointer i) (fr_aliases (pl_frame pl)) ->
    offset_source (fr_aliases (pl_frame (entry_plan f pl))) (KTmp a) (KStorage PoolPointer i)).
  { intros a A. right. unfold entry_plan, share_param_lowers. destruct (shared_flights f); [exact A|].
    unfold share_aliases. cbn [pl_frame fr_aliases]. apply in_map_iff.
    exists (KTmp a,KStorage PoolPointer i). auto. }
  exact (lowered_sources _ _ _ _ _ L O n d _ (or_introl eq_refl) (or_intror eq_refl) (Keep _ N) (Keep _ D)).
Qed.

(** The remaining liveness question concerns the original pointer
    pool, before the compiler redirects any flight. Both names have
    survived fusion and have physical homes. *)
Definition frame_overlap md := forall f pl rc dst n d,
  In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> coexist f dst n d ->
  let kept := materialized f (allocated_blocks pl) in
  has_home (function_temps f) kept n = true -> has_home (function_temps f) kept d = true ->
  exists x, overlap f x (fun a => a = n \/ a = d).

Theorem shared_values_from_overlap md : valid md = Some true -> plain_module md ->
  frame_overlap md -> shared_values md.
Proof.
  intros V Plain Overlap f dst n d off e M Both Seen. unfold function_placement.
  destruct (lower_function _ _) as [pl|] eqn:L; [|discriminate].
  destruct (allocated_context _ _ _) as [rc|] eqn:C; [|discriminate].
  intros _ _ A B. apply (flight_history _ _ _ _ _ _ V Plain M Both Seen).
  assert (Ne : n <> d) by (intros ->; destruct Both as (? & ? & ? & _ & _ & _ & Old & Def); contradiction).
  destruct (classify_slots _ _ _ _ _ _ _ V M L C Ne A B) as [Pool|Rel]; [|exact Rel].
  destruct (Overlap _ _ _ _ _ _ M L C Both (proj1 (lower_slot_home _ _ _ _ _ A))
    (proj1 (lower_slot_home _ _ _ _ _ B))) as (x & O).
  contradiction (Ne (pooled_apart _ _ _ _ _ _ L O Pool)).
Qed.
