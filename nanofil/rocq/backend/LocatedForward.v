(** When a load or store reuses a check from an earlier instruction,
    the machine reads the original pointer instead of the proof name.
    We show that both names hold the same pointer and that the
    [[raw access]] has permission to use it now. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Ops Semantics Validate Runtime
  Machine Dominance Sites Evidence Coverage Walk Steps Identity Invariant Single Persistence Chain Renew Doomed.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectRep SelectDriver
  SelectTyped SelectLiveness LocatedRestrictions LocatedReplay LocatedReuse.
From Backend Require SelectRuntime LocatedLive.
Import ListNotations.

(** The compiler may have reused a register since the check. We look
    up both names in the original function and require each to have
    just one definition. *)
Definition source f q p :=
  let once := single_definitions f in
  match lookup q once with
  | Some (DInst check) =>
      match Evidence.check_fact check with
      | Some fa => match f_p fa with
                   | Tmp n => name_eqb (f_q fa) q && name_eqb n p && once_has once p
                   | _ => false
                   end
      | None => false
      end
  | _ => false
  end.

(** The validator can justify an access with an adjacent check, one
    earlier check, or two checks that bound it on opposite sides.
    All three cases give permission for the actual bytes and rights. *)
Lemma permission ge md fr m b i rest j q x off need :
  checked_module md -> running ge md m fr -> InterpPersistence.I.point_ok ge md m fr ->
  objects_fit (m_regions m) -> fr_doomed fr = None -> fr_at fr = Exec b (i::rest) j ->
  raw_access i = Some (q,x,off,need) ->
  exists ptr, lookup q (fr_env fr) = Some (WPtr ptr) /\
    access_res m (raw_address (ptr_addr ptr) off) (ptr_cap ptr)
      (fst (access_size_align x)) need (snd (access_size_align x)) = Some ok.
Proof.
  intros V [[Member Shape] [Bad|Scope]] Point Fit Good At Raw; [contradiction|].
  rewrite At in Shape. destruct Shape as [Reach _].
  destruct (InterpPersistence.I.point_ok_exec_inv _ _ _ _ _ _ _ Point At)
    as (E & blk & out & k & _ & Found & _ & _ & Suffix & Pos).
  destruct Pos as [(live & Walk & Dom & Holds)|(a & tail & live & Eq & _ & _ & Pair)].
  - destruct (walks_cons _ _ _ _ _ Walk) as (rest' & live' & Step & _).
    specialize (Holds ltac:(unfold relies; rewrite Raw, !orb_true_r; reflexivity)).
    rewrite (checked_inst_rest_generic _ _ _ _ (raw_access_not_special _ _ Raw)) in Step.
    destruct (generic_rest_shape _ _ _ _ _ _ Step) as (_ & _ & Use).
    destruct (Use _ _ _ _ Raw) as (fa & Fact & [Cover|Hull]).
    + destruct (fact_of_in _ _ _ Fact) as [InLive Name].
      destruct (Holds fa InLive) as (ptr & Q & _ & Pass). rewrite Name in Q.
      destruct (covered_access_checked _ _ _ _ _ _ _ _ Fit Cover Pass) as (y & d & r & Access & Permit).
      rewrite Raw in Access. injection Access as -> -> ->. eauto.
    + destruct (skipn_cons _ _ _ _ _ (eq_sym Suffix)) as (_ & _ & Length).
      assert (Site : point_site (fr_fn fr) (fr_at fr) = Some (b,Z.of_nat k))
        by (rewrite At, Suffix; apply point_site_exec; [exact Found|lia]).
      destruct (fn_src_cases md (fr_fn fr)) as [[_ F]|[_ F]]; rewrite F in Hull; cbn [s_once] in Hull.
      * rewrite hull_covered_nil in Hull. discriminate.
      * destruct (hull_access_checked ge md fr m b _ V Member Reach (scope_plain_of _ _ _ Scope) Site
          i q fa live Fit Holds (Dom Reach) Fact Hull) as (ptr & y & d & r & Access & Q & Permit).
        rewrite Raw in Access. injection Access as -> -> ->. eauto.
  - injection Eq as <- _. destruct Pair as [(fa & pre & [Cover| ->] & _ & Holds)|(_ & r & n & args & ptr & -> & _)];
      try discriminate Raw.
    destruct (Holds fa (or_introl eq_refl)) as (ptr & Q & _ & Pass).
    destruct (covered_access_checked _ _ _ _ _ _ _ _ Fit Cover Pass) as (y & d & r & Access & Permit).
    rewrite Raw in Access. injection Access as -> -> -> ->. eauto.
Qed.

(** A store can name a proof without mentioning the pointer that the
    machine will read. We replay the earlier check to show that it
    copied that pointer and that neither name has changed since. *)
Lemma same_pointer ge md fr m D b i rest j q x off need p ptr :
  checked_module md -> In (IFunc (fr_fn fr)) md -> scope_holds ge fr m ->
  LocatedLive.ready (fr_fn fr) D (fr_at fr) -> fr_at fr = Exec b (i::rest) j ->
  raw_access i = Some (q,x,off,need) -> source (fr_fn fr) q p = true ->
  lookup q (fr_env fr) = Some (WPtr ptr) -> D q /\ D p /\ lookup p (fr_env fr) = Some (WPtr ptr).
Proof.
  intros V Member Scope Ready At Raw Test Q. unfold source in Test. cbv zeta in Test.
  destruct (lookup q (single_definitions (fr_fn fr))) as [[|ph|check]|] eqn:Def; try discriminate.
  destruct (Evidence.check_fact check) as [fa|] eqn:Fact; [|discriminate].
  destruct (f_p fa) as [n| |] eqn:Input; try discriminate.
  repeat rewrite andb_true_iff in Test. destruct Test as [[Name N] Once].
  apply name_eqb_true in Name, N. subst n.
  rewrite At in Ready. inversion Ready as [| |blk k ins Found Reach Suffix Bound [_ Defined]]; subst b j ins.
  pose proof (point_site_exec _ _ _ _ (b_jump blk) Found Bound) as Site. rewrite Suffix, <- At in Site.
  destruct (skipn_cons _ _ _ _ _ Suffix) as (Nth & _).
  pose proof (operand_at md fr _ _ V Member Reach Site blk k i q Found Nth eq_refl
    (raw_access_uses _ _ _ _ _ Raw) ltac:(unfold once_has; now rewrite Def)) as Dom.
  pose proof (check_fact_uses _ _ _ Fact Input) as Uses.
  pose proof (operand_dominating _ _ _ _ _ _ _ V Member Reach Def Dom Uses Once) as Earlier.
  destruct (dominating_replays _ _ _ _ _ _ _ Scope Site Def (check_fact_replayable _ _ Fact) Dom)
    as (old & mem & e & ls & after & Step & Result & Args & _).
  destruct Dom as (s & d & _ & Pos & Before), Earlier as (t & a & _ & Loc & Prior).
  split; [exact (Defined _ _ _ Pos Before)|]. split; [exact (Defined _ _ _ Loc Prior)|].
  destruct (Evidence.access_fact_some _ _ Fact) as [fb Access].
  destruct (check_like_continue _ _ _ _ _ _ _ _ _ Fact Access Step) as (_ & _ & _ & pp & -> & Value & _).
  rewrite Name, lookup_put_same, Q in Result. injection Result as ->.
  rewrite Input in Value. cbn [value_x] in Value. rewrite (Args _ Uses Once) in Value.
  destruct (lookup p (fr_env fr)) as [[]|]; try discriminate; exact Value.
Qed.

Definition forward_at w md ge c l := forall b i rest j q x off need p,
  let fr := frame_of (layout_of md) (lc_frame l) in
  SelectRuntime.ready w md c -> reached md ge c l -> fr_doomed fr = None ->
  fr_at fr = Exec b (i::rest) j -> raw_access i = Some (q,x,off,need) ->
  source (fr_fn fr) q p = true -> needed (fr_fn fr) (fr_at fr) p ->
  exists ptr, lookup q (fr_env fr) = Some (WPtr ptr) /\ lookup p (fr_env fr) = Some (WPtr ptr) /\
    access_res (lc_mem l) (raw_address (ptr_addr ptr) off) (ptr_cap ptr)
      (fst (access_size_align x)) need (snd (access_size_align x)) = Some ok.

(** The raw access tells us that the validator ran its check pass.
    We use the same IR frame to recover permission and to identify
    the original pointer. *)
Theorem current_forward w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> (SelectRuntime.ready w md c -> reached md ge c l ->
    checked_module md -> replay md ge c l) -> forward_at w md ge c l.
Proof.
  intros V Plain Reads Env Replay b i rest j q x off need p fr Ready Run Good At Raw Test Live.
  destruct (reached_ready _ _ _ _ _ V Plain Reads Env Ready Run) as [InFile [Defined Site]].
  assert (Valid : checked_module md).
  { split; [exact V|]. change (lf_at (lc_frame l) = Exec b (i::rest) j) in At. rewrite At in Site.
    inversion Site as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
    apply existsb_exists. exists (IFunc (lf_fn (lc_frame l))). split; [exact InFile|].
    apply existsb_exists. exists blk. split; [exact (proj1 (find_block_in _ _ _ Found))|].
    apply orb_true_iff. left. apply existsb_exists. exists i. split.
    - destruct (skipn_cons _ _ _ _ _ Suffix) as (N & _). now apply nth_error_In in N.
    - destruct i as [d cls op vs| | | | | | | | | | ]; try reflexivity; try discriminate Raw.
      destruct op; reflexivity || discriminate Raw. }
  destruct (Replay Ready Run Valid) as (Fit & _ & Witness).
  destruct (Witness Valid) as (state & fuel & init & first & _ & _ & Link & [Running _] & [(_ & _ & Point) _]).
  subst fr. destruct Link as [f e st ls why pt cs ds m fuel' D Member Stack Here Names Agree].
  set (ir := mkFrame f e ls why pt).
  change (fr_doomed ir = None) in Good. change (fr_at ir = Exec b (i::rest) j) in At.
  change (running ge md m ir) in Running.
  destruct Point as [Bad|Point]; [exact (False_rect _ (Bad Good))|].
  destruct (permission ge md ir m b i rest j q x off need Valid Running Point Fit Good At Raw)
    as (ptr & Q & Permit).
  destruct Running as [_ [Bad|Scope]]; [contradiction|].
  destruct (same_pointer ge md ir m D b i rest j q x off need p ptr Valid Member Scope Here At Raw Test Q)
    as (Dq & Dp & Pval).
  assert (Use : needed f pt q).
  { apply operand. change (In q (next_uses (fr_at ir))). rewrite At. exact (raw_access_uses _ _ _ _ _ Raw). }
  exists ptr. split; [exact (eq_trans (eq_sym (Agree q (conj Dq Use))) Q)|].
  split; [exact (eq_trans (eq_sym (Agree p (conj Dp Live))) Pval)|exact Permit].
Qed.

Corollary selection_forward w family md ge : validated md -> SelectDriver.covered family md ->
  program_environment md ge -> (forall x, family md x = true -> restricted md x) ->
  forall c l, forward_at w md ge c l.
Proof.
  intros V Covered Env Restrict c l. exact (current_forward w md ge c l V (proj1 Covered)
    (proj1 (proj2 Covered)) Env (fixed_replay w family md ge V Covered Env Restrict c l)).
Qed.
