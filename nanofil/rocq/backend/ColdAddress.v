(** A checked address can name a stack object, so the ordinary pointer
    invariant does not cover it. We follow each address back to a
    pointer operand or to a local slot. Neither source can give the
    caller a writable [[capability]] for a read-only global. *)
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Machine Validate
  Cfg Dominance Sites Walk Invariant Identity Steps Evidence ExternalCalls ExternalMachine Single.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedCuts LocatedSharedCaps
  LocatedBindings LocatedMemory LocatedResult OpenIR ColdContents ColdCut ColdPermission.
From Backend Require Marked LocalBind LinkedRows Amd64AllocatedClasses FrozenCold ColdPublication ColdExclusive.
Import ListNotations.
Local Open Scope Z_scope.

(** Reusing a previous check can change which tests the machine runs.
    The IR still returns one of the input pointers, including its full
    object identity and permission. *)
Lemma operand o m xs q t : op_result_ok o A = true ->
  op_res o A xs m = Some (OpRes (RVal (WPtr q)) t) -> In (WPtr q) xs.
Proof.
  intros OK E. destruct o; try discriminate OK;
    try solve [destruct k; discriminate OK]; try solve [destruct t0; discriminate OK];
    unfold op_res,op_res_int,checked_res,half_res in E; cases E; inversion E; subst.
  all: try match goal with H : renew_res _ _ _ = Some _ |- _ => apply LocalBind.renewed in H; subst end.
  all: simpl; auto.
Qed.

Section Table.
Variable p : Z.
Definition clean f e := forall n q, In (n,A) (temp_defs f) ->
  lookup n e = Some (WPtr q) -> ptr_cap q <> Obj (global_id p).
Definition skips f names := forall n, In (n,A) (temp_defs f) -> ~ In n names.
Definition safe c := clean (fr_fn (c_frame c)) (fr_env (c_frame c)) /\
  Forall (fun pair => let fr := fst pair in clean (fr_fn fr) (fr_env fr) /\
    skips (fr_fn fr) (result_names (pd_res (snd pair)))) (c_callers c).

Lemma value ge c extra : state p extra ge c -> safe c -> forall k v q,
  value_x ge (fr_env (c_frame c)) k v = Some (WPtr q) -> ptr_cap q <> Obj (global_id p).
Proof.
  intros (_ & _ & (((G & _) & (Env & _) & _) & _) & _) [Check _] k v q X.
  destruct v; cbn [value_x] in X.
  - destruct (lookup _ _) as [[|a|]|] eqn:L; try discriminate; destruct k; try discriminate;
      injection X as <-; (destruct (Env _ _ L) as [D|Good]; [exact (Check _ _ D L)|exact (denied _ _ _ _ Good)]).
  - cases X; injection X as <-; discriminate.
  - destruct (lookup _ _) eqn:L; injection X as <-; [|discriminate].
    destruct (lookup_some_in _ _ _ _ L) as (n & _ & I). apply in_map with (f:=@snd name ptr) in I.
    exact (denied _ _ _ _ (G _ I)).
Qed.

Lemma arguments ge c extra : state p extra ge c -> safe c -> forall cs vs xs,
  map2_option (value_x ge (fr_env (c_frame c))) cs vs = Some xs ->
  forall q, In (WPtr q) xs -> ptr_cap q <> Obj (global_id p).
Proof.
  intros S C cs. induction cs; intros [|v vs] xs E q I; try discriminate.
  - injection E as <-. contradiction.
  - cbn [map2_option] in E. cases E. injection E as <-. destruct I as [->|I].
    + eapply value; eassumption.
    + eapply IHcs; eassumption.
Qed.

Lemma destinations ge c extra : state p extra ge c -> safe c -> addresses p ge c.
Proof.
  intros S C l i rest j At. destruct i; try exact I; try solve [intros q X; eapply value; eassumption].
  destruct o; try exact I. intros cs xs Classes Args. destruct xs as [|[|q|] xs]; try exact I.
  exact (arguments _ _ _ S C _ _ _ Args q (or_introl eq_refl)).
Qed.

(** Validation keeps address names out of parameter lists and call
    results. A returning call can therefore restore the saved fact
    without any assumption about the returned pointer. *)
Lemma packet md f xs fr : valid md = Some true -> In (IFunc f) md ->
  packet_frame f xs = Some fr -> clean (fr_fn fr) (fr_env fr).
Proof.
  intros V M. destruct xs as [xs ys]. unfold packet_frame. destruct (Nat.ltb _ _); [discriminate|].
  destruct (fn_blocks f); [discriminate|]. intros [= <-] n q D. cbn [fr_env fr_fn] in *.
  assert (N : ~ In n (map snd (fn_params f))).
  { intro I. apply in_map_iff in I as ([k d] & E & H). cbn in E. subst d.
    pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [P _].
    apply forallb_forall with (x:=(k,n)) in P; auto.
    assert (K : In (n,k) (temp_defs f)) by (apply in_or_app; left; apply in_map_iff; now exists (k,n)).
    pose proof (unique_class _ _ _ _ (valid_temp_names _ _ V M) K D). subst k. discriminate. }
  clear - N. generalize (firstn (length (fn_params f)) xs). revert N. generalize (fn_params f).
  match goal with |- forall ps, _ -> forall ws, lookup _ (fold_left ?step _ _) = _ -> _ =>
    enough (Fold : forall ps ws e, ~ In n (map snd ps) -> lookup n e = None ->
      lookup n (fold_left step (combine ps ws) e) = None) by
      (intros ps No ws; rewrite Fold by auto; discriminate) end.
  intro ps. induction ps as [|[k d] ps IH]; intros [|x ws] e No Old; try exact Old.
  cbn [combine fold_left fst snd]. apply IH; [intro H; apply No; now right|].
  rewrite lookup_put_ne; [exact Old|intro E; apply No; now left].
Qed.

Lemma restore f r o e e' : clean f e -> skips f (result_names r) ->
  returned_env r o e = Some e' -> clean f e'.
Proof. intros C N B n q D. rewrite (returned_env_other _ _ _ _ _ B (N n D)). exact (C n q D). Qed.

Lemma phi md f b ge from e t : valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  phis_env ge (b_phis b) from e = Some t -> clean f e -> clean f t.
Proof.
  intros V M B Phis C n q D. rewrite (phis_env_other _ _ _ _ _ _ Phis); [exact (C n q D)|].
  intro I. apply in_map_iff in I as ([d k args] & Eq & H). cbn in Eq. subst d.
  pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
  apply forallb_forall with (x:=b) in P; auto. apply andb_true_iff in P as [P _].
  apply forallb_forall with (x:=Phi n k args) in P; auto.
  assert (K : In (n,k) (temp_defs f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
    apply in_or_app. left. apply in_map_iff. now exists (Phi n k args). }
  pose proof (unique_class _ _ _ _ (valid_temp_names _ _ V M) K D). subst k. discriminate.
Qed.

Definition defines f i := forall n, In (n,A) (temp_defs f) -> In n (map fst (inst_temp_defs i)) ->
  exists o args, i = Let n A o args.

Lemma current md f D l i rest j : valid md = Some true -> In (IFunc f) md ->
  ready f D (Exec l (i::rest) j) -> valid_inst md (temp_defs f) i = true /\ defines f i.
Proof.
  intros V M R. inversion R as [| |b z ins F Reach K Bound Scope]; subst.
  pose proof (proj1 (find_block_in _ _ _ F)) as B.
  pose proof (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))) as H.
  split.
  - pose proof (proj1 (proj2 (block_checks _ _ _ V M B))) as U. now apply forallb_forall with (x:=i) in U.
  - intros n Dn I. apply in_map_iff in I as ([d k] & Eq & Def). cbn in Eq. subst d.
    assert (T : In (n,k) (temp_defs f)).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|].
      apply in_or_app. right. apply in_flat_map. now exists i. }
    pose proof (unique_class _ _ _ _ (valid_temp_names _ _ V M) T Dn). subst k.
    pose proof (proj1 (restrictions _ _ V M)) as P. apply andb_true_iff in P as [_ P].
    apply forallb_forall with (x:=b) in P; auto. apply andb_true_iff in P as [_ P].
    apply forallb_forall with (x:=i) in P; auto.
    destruct i; try contradiction.
    + destruct Def as [E|[]]. injection E as -> ->. eauto.
    + destruct Def as [E|[]]. discriminate.
    + apply andb_true_iff in P as [P _]. apply forallb_forall with (x:=(n,A)) in P; [discriminate|exact Def].
    + apply andb_true_iff in P as [P _]. apply forallb_forall with (x:=(n,A)) in P; [discriminate|exact Def].
    + apply in_map_iff in Def as (x & E & _). discriminate.
Qed.

Lemma call_names f i r : defines f i ->
  ((exists cl args, i = Call r cl args) \/ (exists cl args, i = RawCall r cl args)) ->
  skips f (result_names r).
Proof.
  intros Def [(cl & args & ->)|(cl & args & ->)] n D I.
  - rewrite <- (call_defs r cl args) in I. destruct (Def n D I) as (? & ? & E). discriminate.
  - rewrite <- (raw_call_defs r cl args) in I. destruct (Def n D I) as (? & ? & E). discriminate.
Qed.

(** A local check constructs a writable pointer from a frame slot.
    Its provenance comes from the allocation history rather than an
    operand. A deferred check failure copies the original pointer. *)
Lemma instruction ge c extra i out od e ls t : state p extra ge c -> safe c ->
  ~ In (Some (global_id p)) (map snd (fr_locals (c_frame c))) ->
  valid_inst (ge_module ge) (temp_defs (fr_fn (c_frame c))) i = true -> defines (fr_fn (c_frame c)) i ->
  inst_step ge (c_frame c) (c_mem c) i = Some out -> doomed_result ge (c_frame c) (c_mem c) i out = Some od ->
  fst od = IContinue e ls t -> clean (fr_fn (c_frame c)) e.
Proof.
  intros S C No U Def X Doom E n q D L.
  assert (Ord : out = IContinue e ls t \/
    exists d v x, value_x ge (fr_env (c_frame c)) P v = Some x /\ e = put d x (fr_env (c_frame c))).
  { destruct (ahead_inst i) eqn:Ahead.
    - destruct i; try discriminate. destruct k; try discriminate. destruct o; try discriminate.
      destruct args as [|v [|w args]]; try discriminate.
      unfold doomed_result in Doom. destruct out; try (injection Doom as <-; now left).
      destruct o; try (injection Doom as <-; now left).
      + destruct why; try (injection Doom as <-; now left).
        destruct (value_x _ _ _ _) as [x|] eqn:Y; [|discriminate]. injection Doom as <-. injection E as <- _ <-.
        right. eauto 8.
      + destruct (fr_doomed (c_frame c)),why; injection Doom as <-; discriminate.
    - rewrite (doomed_result_other _ _ _ _ _ Ahead) in Doom. destruct out; try (injection Doom as <-; now left).
      destruct o; try (injection Doom as <-; now left). destruct (fr_doomed (c_frame c)),why; injection Doom as <-; discriminate. }
  destruct Ord as [->|(d & v & x & Y & ->)].
  2: { rewrite lookup_put_name in L. destruct (name_eqb n d); [injection L as ->; eapply value; eassumption|exact (proj1 C n q D L)]. }
  assert (Dec : forall a b : name, {a=b}+{a<>b}).
  { intros a b. destruct (name_eqb a b) eqn:H; [left; now apply name_eqb_true|right; now apply name_eqb_false]. }
  destruct (in_dec Dec n (map fst (inst_temp_defs i))) as [I|N].
  2: { rewrite (inst_step_env _ _ _ _ _ _ _ X n N) in L. exact (proj1 C n q D L). }
  destruct (Def _ D I) as (o & args & ->).
  destruct (special_let o) eqn:Special.
  - destruct o; try discriminate Special; unfold inst_step,bind_res,checked_res in X; cases X; inversion X; subst.
    all: destruct r0; try discriminate; injection Heqr1 as <-.
    all: rewrite lookup_put_same in L; injection L as <-; intro Bad; injection Bad as Eq; apply No.
    all: match goal with H : lookup _ (fr_locals _) = Some (Some _) |- _ =>
      destruct (lookup_some_in _ _ _ _ H) as (key & _ & Member); rewrite <- Eq; exact (in_map (@snd name (option oid)) _ _ Member) end.
  - rewrite (inst_step_let _ _ _ _ _ _ _ Special) in X. destruct (op_arg_classes _ _) as [cs|] eqn:Classes; [|discriminate].
    pose proof (proj1 (let_checks _ _ _ _ _ _ _ U Classes)) as OK.
    cbv beta iota zeta in X. destruct (map2_option _ _ _) eqn:Args; [|discriminate].
    destruct (op_res _ _ _ _) as [[[x| |] u| |]|] eqn:Y; try discriminate. injection X as <- _ <-.
    rewrite lookup_put_same in L. injection L as ->. exact (arguments _ _ _ S C _ _ _ Args q (operand _ _ _ _ _ OK Y)).
Qed.

Lemma advance ge extra c d : valid (ge_module ge) = Some true -> state p extra ge c -> safe c ->
  ~ In (Some (global_id p)) (map snd (fr_locals (c_frame c))) ->
  open_step (E_roots extra) ge c d -> safe d.
Proof.
  intros V S C No Step. pose proof S as (_ & (_ & M & _ & D & R & _) & _).
  pose proof C as [Old Saved]. destruct Step as [c d Step|c site xs o t e Site Args Effect Bind].
  2: { destruct (site_instruction _ _ _ Site) as (_ & i & At & Kind). rewrite At in R.
       split; [|exact Saved]. eapply restore; [exact Old| |exact Bind].
       apply (call_names _ _ _ (proj2 (current _ _ _ _ _ _ _ V M R))).
       destruct Kind as [->|[q ->]]; eauto 6. }
  destruct (fr_at (c_frame c)) as [xs l|l from|l [|i rest] j] eqn:At.
  - inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d]; unfold step in H; rewrite At in H;
      destruct xs as [|x xs]; try discriminate; try (destruct (negb _); try discriminate).
    all: inversion H; subst; split; [|exact Saved]; intros n q' T; cbn [c_frame fr_env fr_fn] in *;
      rewrite lookup_put_ne; [exact (Old _ _ T)|intro Eq; subst n; discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V M T)].
  - inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d].
    + destruct (step_enter _ _ _ _ _ At H) as (b & e & F & Phis & ->).
      split; [exact (phi _ _ _ _ _ _ _ V M (proj1 (find_block_in _ _ _ F)) Phis Old)|exact Saved].
    + exfalso. exact (step_enter_fresh _ _ _ _ _ _ At H).
  - inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d]; unfold step in H; rewrite At in H.
    + destruct (InterpSingle.I.jump_step_next _ _ _ _ _ H) as [(target & _ & ->)|(_ & o & Ret)]; [exact C|].
      destruct (return_step_env _ _ _ Ret) as (fr & pd & cs & v & e & Stack & Bind & Eq).
      rewrite Stack in Saved. inversion Saved as [|pair tail [Caller Skip] Rest]; subst.
      rewrite Eq. split; [exact (restore _ _ _ _ _ Caller Skip Bind)|exact Rest].
    + exfalso. exact (jump_step_not_fresh _ _ _ _ _ _ H).
  - destruct (current _ _ _ _ _ _ _ V M R) as [U Def].
    inversion Step as [u v H|u q k a H Fresh]; subst u; [subst v|subst d];
      destruct (step_exec_cons _ _ _ _ _ _ _ At H ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & X & Doom & NextStep); pose proof (continued _ _ _ _ _ _ Doom) as Cases.
    + destruct (inst_next_next _ _ _ _ _ _ _ NextStep) as [(e & ls & m & E & ->)|(g & ys & pd & callee & E & Frame & ->)].
      * split; [exact (instruction ge c extra i out od e ls m S C No U Def X Doom E)|exact Saved].
      * destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
        split; [exact (packet _ _ _ _ V (proj1 (inst_step_call_shape _ _ _ _ _ _ _ X)) Frame)|].
        constructor; [split; [exact Old|exact (call_names _ _ _ Def (inst_step_call_pending _ _ _ _ _ _ _ X))]|exact Saved].
    + destruct (inst_next_fresh _ _ _ _ _ _ _ _ NextStep) as (h & E & Eq).
      destruct Cases as [<-|[(o & Bad)|(? & ? & ? & ? & ? & _ & Bad)]]; try congruence. rewrite E in X.
      assert (N : skips (fr_fn (c_frame c)) (map fst (inst_temp_defs i))).
      { intros n Dn I. destruct (Def _ Dn I) as (op & vs & ->).
        destruct (inst_step_fresh_shape _ _ _ _ _ _ X) as [(d & k' & al & args & Y & _)|(? & ? & Y & _)]; [|discriminate].
        injection Y as -> <- -> ->. discriminate (proj1 (let_checks _ _ _ _ _ _ [L] U eq_refl)). }
      pose proof (inst_step_fresh_env _ _ _ _ _ _ X a) as Keep. rewrite Eq. destruct (h a) as [[e ls] t].
      split; [|exact Saved]. intros n v Dn. cbn [c_frame fr_fn fr_env fst] in *.
      rewrite (Keep n (N n Dn)). exact (Old _ _ Dn).
Qed.

(** The stack ledger records which identities a frame can claim. A
    fresh local cannot claim an existing global, even after a frame
    returns and a later allocation reuses its address. *)
Theorem protect extra ge f xs fr m fuel last :
  let first := mkConfig fr [] m fuel in
  valid (ge_module ge) = Some true -> ge_free ge = free_res -> canonical_environment ge ->
  exposed ge p -> packet_frame f xs = Some fr -> freed_empty (m_regions m) ->
  state p extra ge first -> atomic p extra ge first last -> protected p extra ge first last.
Proof.
  intros first V Free Env Ex Frame Empty S Atomic.
  apply ColdPermission.protect; [exact Ex|exact V|exact Free|exact Env|exact S| |exact Atomic].
  pose proof S as (Bytes & (_ & M & _) & [((G & _) & _) _] & _).
  destruct (G _ Ex) as (obj & At & Kind & _).
  assert (Book : LinkedRows.book m m (LinkedRows.frames first)).
  { apply LinkedRows.begin_book; [exact Empty|]. intros b (ls & [<-|[]] & Hit).
    unfold first in Hit. destruct xs. unfold packet_frame in Frame. destruct (Nat.ltb _ _); [discriminate|].
    destruct (fn_blocks f); [discriminate|]. injection Frame as <-. cbn [c_frame fr_locals] in Hit.
    rewrite map_map in Hit. apply in_map_iff in Hit as (x & Bad & _). discriminate. }
  assert (Start : safe first).
  { split; [|constructor]. change (In (IFunc (fr_fn fr)) (ge_module ge)) in M.
    rewrite (proj1 (call_frame_entry _ _ _ Frame)) in M. exact (packet _ _ _ _ V M Frame). }
  intros c d Before Step After. apply (destinations _ _ _ (run _ _ _ _ _ Ex V Free Env Before S)).
  enough (Trace : forall a b, open_reachable (E_roots extra) ge a b ->
    open_reachable (E_roots extra) ge first a -> safe a -> safe b) by
    (exact (Trace _ _ Before (rt_refl _ _ _) Start)).
  intros a b Path. induction Path as [a b One|a|a u b L IH R J]; intros Prefix Old; [|exact Old|].
  - pose proof (run _ _ _ _ _ Ex V Free Env Prefix S) as State.
    eapply advance; [exact V|exact State|exact Old| |exact One].
    destruct (LinkedRows.path_book _ _ _ _ _ (LinkedRows.leaves_roots extra) Free Env Prefix (conj Bytes Book)) as [_ B].
    assert (Global : r_kind obj <> Heap) by (rewrite <- Kind; discriminate).
    destruct (LinkedRows.untouched _ _ _ B (global_id p) obj At (or_introl Global)) as [_ No].
    intro Hit. apply No. exists (fr_locals (c_frame a)). split; [now left|exact Hit].
  - apply J; [eapply rt_trans; eassumption|now apply IH].
Qed.
End Table.

(** The loader installs only live regions. Its initial state therefore
    satisfies the stack history requirement without a separate scan. *)
Theorem at_cut data hs s frames gs md resolve table n its p extra ge f xs fr m fuel last :
  let first := mkConfig fr [] m fuel in
  FrozenCold.start data hs s frames gs md resolve table n its p = true ->
  ColdExclusive.check (map Frozen.region_of data) p (p + 8 * Z.of_nat (length its)) = true ->
  m = FrozenCold.logical data hs s (Some (p,map (FrozenCold.target resolve) its)) ->
  valid (ge_module ge) = Some true -> ge_free ge = free_res -> canonical_environment ge ->
  exposed ge p -> packet_frame f xs = Some fr -> state p extra ge first ->
  atomic p extra ge first last -> open_reachable (E_roots extra) ge first last ->
  ColdPublication.contents (c_mem last) p resolve its.
Proof.
  intros first Test Scan Init V Free Env Ex Frame S Atomic Run.
  refine (ColdExclusive.at_cut _ _ _ _ _ _ _ _ _ _ _ _ _ first last Test Scan Init Free _ Run).
  refine (protect p extra ge f xs fr m fuel last V Free Env Ex Frame _ S Atomic).
  rewrite Init. intros b r F Dead.
  rewrite (proj1 (proj1 (FrozenCold.regions data hs s (Some (p,map (FrozenCold.target resolve) its)))) _ _ F) in Dead.
  discriminate.
Qed.

(** Two pointers can have the same numeric address while carrying
    different permissions or generations. Reuse compares both. *)
Section Controls.
Definition m := mkMem (fun _ => 0) [mkRegion (global_id 4096) 4112 GlobalData Live]
  (fun _ => CNone) (fun _ => None).
Definition reuse rights cap := op_res (Renew 0 8 rights 8) A
  [WPtr (mkPtr 4104 (Ro (global_id 4096))); WPtr (mkPtr 4104 cap)] m.
Example read : reuse Read (Ro (global_id 4096)) =
  Some (OpRes (RVal (WPtr (mkPtr 4104 (Ro (global_id 4096))))) m).
Proof. reflexivity. Qed.
Example write : reuse Write (Ro (global_id 4096)) = Some (OpRes (RTrap Readonly) m).
Proof. reflexivity. Qed.
Example changed_permission : reuse Write (Obj (global_id 4096)) = Some (OpRes (RUnchecked Alias) m).
Proof. reflexivity. Qed.
Example changed_generation : reuse Read (Ro (new_id m 4096)) = Some (OpRes (RUnchecked Alias) m).
Proof. reflexivity. Qed.
End Controls.
