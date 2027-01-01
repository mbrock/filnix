(** Two accesses can share a bounds [[check]] even when they read
    different fields. We trace the base pointer back to the check
    and show that its address and [[lower]] have stayed the same. *)

From Stdlib Require Import List ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Validate Walk Dominance Evidence.
From Nanofil Require Machine Steps Invariant.
From Backend Require Import Plan Regs Located LocatedAllocation LocatedLive LocatedNeed SelectDriver
  SelectHomes SelectLiveness SelectForwardWindow Gimso SelectRep LocatedCuts LocatedBindings.
Import ListNotations.
Local Open Scope Z_scope.

Lemma checked_step ge f e ls why l tail j cs m fuel o args p q cfg fa :
  let i := Let q A o args in
  seed_op o = true -> check_fact i = Some fa -> f_q fa = q -> f_p fa = Tmp p ->
  step_rel ge (mkConfig (Semantics.mkFrame f e ls why (Exec l (i :: tail) j)) cs m fuel) cfg ->
  exists ptr, lookup p e = Some (WPtr ptr) /\
    Coverage.check_passes m ptr (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) /\
    lookup q (fr_env (c_frame cfg)) = Some (WPtr ptr).
Proof.
  intros i Op Fact Name Src S. set (fr := Semantics.mkFrame f e ls why (Exec l (i::tail) j)) in *.
  assert (Normal : Machine.special_let o = false) by (destruct o; discriminate || reflexivity).
  assert (Result : exists env locals mem, inst_step ge fr m i = Some (IContinue env locals mem) /\
    fr_env (c_frame cfg) = env).
  { inversion S as [c c' Step|c a k base Step Fresh];
      cbn [Semantics.step c_frame c_mem fr fr_at fr_doomed] in Step;
      destruct (match why with Some reason => if ahead_transparent i then None else Some reason | None => None end) eqn:Stop;
      try discriminate; destruct (inst_step ge fr m i) as [out|] eqn:Run; try discriminate.
    all: pose proof Run as Eval; unfold i in Eval; rewrite Machine.inst_step_let in Eval by assumption;
      cbn zeta in Eval; destruct (op_arg_classes _ _) as [ks|]; try discriminate;
      destruct (map2_option _ _ _) as [xs|]; try discriminate; destruct (op_res _ _ _ _) as [[r m'|bad|req cont]|] eqn:Res; try discriminate.
    all: try solve [destruct (Steps.op_res_alloc_op _ _ _ _ _ _ Res) as [al Alloc]; rewrite Alloc in Op; discriminate].
    all: try destruct r as [val|fault|unchecked]; injection Eval as <-;
      clear -Step Op; unfold i in Step; destruct o; try discriminate Op;
      try solve [discriminate Step|destruct why,unchecked; discriminate Step].
    all: injection Step as <-; do 3 eexists; split; reflexivity. }
  destruct Result as (env & locals & mem & Run & Out).
  destruct (Evidence.access_fact_some _ _ Fact) as [fb Access].
  destruct (check_like_continue _ _ _ _ _ _ _ _ _ Fact Access Run) as (_ & _ & _ & ptr & -> & Input & OK & _).
  rewrite Src in Input. cbn [value_x fr fr_env] in Input.
  destruct (lookup p e) as [[|x|]|]; try discriminate. injection Input as ->.
  exists ptr. split; [reflexivity|]. split; [exact OK|now rewrite Out,Name,lookup_put_same].
Qed.

Lemma same_home_refl x : same_home x x = true.
Proof.
  destruct x as [r|a|n b]; [destruct r; reflexivity|apply Z.eqb_refl|].
  cbn [same_home]. rewrite (proj2 (name_eqb_true n n) eq_refl). now destruct b.
Qed.

Lemma avoids_cell pm d k h : avoids pm h d = true -> ~ occupies pm d k h.
Proof.
  unfold avoids. intros Test [->|[_ ->]]; rewrite same_home_refl in Test; [discriminate|now rewrite orb_true_r in Test].
Qed.

Lemma same_name (x y : name) : {x=y}+{x<>y}.
Proof. destruct (name_eqb x y) eqn:E; [left; now apply name_eqb_true|right; now apply name_eqb_false]. Qed.

(** A [[phi]] writes its destination even when the incoming value already
    occupies the right register. Only the three cells that carry the
    earlier check need to stay unchanged. *)
Lemma phi_cells f b pm p q e e' st last :
  In b (fn_blocks f) -> pm_temps pm = function_temps f -> NoDup (map fst (function_temps f)) ->
  forallb (carries pm p q) (b_phis b) = true ->
  LocatedLive.changes (map Single.phi_name (b_phis b)) e e' -> writes pm (map Single.phi_name (b_phis b)) e e' st last ->
  forall h, In h [pm_home pm p; pm_lower pm p; pm_home pm q] -> last h = st h.
Proof.
  intros Block Temps Unique Test Change [_ W] h Hit. apply W. intros d k Member Def.
  assert (InD : In d (map Single.phi_name (b_phis b))).
  { destruct (in_dec same_name d (map Single.phi_name (b_phis b))) as [Yes|No]; [exact Yes|].
    destruct Def as [Yes|Diff]; [exact Yes|elim Diff; now apply Change]. }
  apply in_map_iff in InD as ([n j pairs] & Eq & Ph). cbn in Eq. subst n.
  assert (Class : In (d,j) (function_temps f)).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact Block|].
    apply in_or_app. left. apply in_map_iff. exists (Phi d j pairs). now split. }
  rewrite Temps in Member. rewrite (unique_class _ _ _ _ Unique Member Class).
  apply forallb_forall with (x:=Phi d j pairs) in Test; [|exact Ph].
  cbn [carries] in Test. apply andb_true_iff in Test as [Data Lower]. apply andb_true_iff in Data as [_ Data].
  assert (Not : away pm p q h <> true).
  { unfold away. destruct Hit as [<-|[<-|[<-|[]]]]; rewrite same_home_refl; now rewrite ?orb_true_r. }
  intros [->|[-> ->]]; contradiction.
Qed.

Lemma flight_result ge f e ls why l tail j cs m fuel d op args src cfg :
  step_rel ge (mkConfig (Semantics.mkFrame f e ls why
    (Exec l (Flight d op args (LowerOf (Tmp src)) :: tail) j)) cs m fuel) cfg ->
  exists a b cap, lookup src e = Some (WPtr (mkPtr a cap)) /\
    lookup d (fr_env (c_frame cfg)) = Some (WPtr (mkPtr b cap)).
Proof.
  intros S. inversion S as [c c' Step|c a k base Step Fresh];
    cbn [Semantics.step c_frame c_mem fr_at fr_doomed] in Step;
    destruct why; cbn [ahead_transparent] in Step; try discriminate;
    cbn [inst_step flight_cap value_x fr_env] in Step;
    destruct (map_option _ _) as [xs|]; try discriminate;
    destruct (alu _ _ _) as [[v| |]|]; try discriminate;
    destruct (lookup src e) as [[|[u cap]|]|]; try discriminate;
    injection Step as <-; do 3 eexists; (split; [reflexivity|apply lookup_put_same]).
Qed.

Lemma unchanged pm p q i e e' st last : passes pm p q i = true ->
  (copies_lower pm (pm_lower pm p) i = true -> last (pm_lower pm p) = st (pm_lower pm p)) ->
  LocatedLive.changes (map fst (inst_temp_defs i)) e e' -> writes pm (map fst (inst_temp_defs i)) e e' st last ->
  forall h, In h [pm_home pm p;pm_lower pm p;pm_home pm q] -> last h = st h.
Proof.
  intros Test Copy Change [_ W] h Hit.
  assert (Cases : last h = st h \/ pm_home pm p = h \/ pm_home pm q = h \/
    (pm_lower pm p = h /\ copies_lower pm (pm_lower pm p) i = false)).
  { destruct Hit as [E|[<-|[E|[]]]]; auto. destruct (copies_lower _ _ _); auto 6. }
  destruct Cases as [Done|Cases]; [exact Done|]. apply W. intros d k Member Def.
  assert (InD : In d (map fst (inst_temp_defs i))).
  { destruct Def as [H|Diff]; [exact H|].
    destruct (in_dec same_name d (map fst (inst_temp_defs i))) as [InList|Absent]; [exact InList|].
    elim Diff. now apply Change. }
  apply in_map_iff in InD as ([name cls] & <- & D).
  unfold passes in Test. apply andb_true_iff in Test as [_ Test]. destruct (inst_call i); try discriminate.
  apply forallb_forall with (x:=(name,cls)) in Test; [|exact D]. rewrite !andb_true_iff in Test.
  apply avoids_cell. destruct Cases as [<-|[<-|[<- C]]]; try tauto. rewrite C,orb_false_r in Test. tauto.
Qed.

Lemma check_form p q i : starts_check p q i = true ->
  exists o args fa, i = Let q A o args /\ seed_op o = true /\ check_fact i = Some fa /\
    f_q fa = q /\ f_p fa = Tmp p /\ f_lo fa < f_hi fa.
Proof.
  unfold starts_check. destruct i; try discriminate. destruct k; try discriminate.
  destruct (check_fact _) as [fa|] eqn:Fact; [|discriminate].
  rewrite !andb_true_iff,name_eqb_true,Z.ltb_lt. intros [[[Op <-] Src] Pos].
  apply value_eqb_eq in Src. exists o,args,fa. repeat split; try assumption; [|now symmetry].
  destruct o; try discriminate; destruct args as [|v1 [|v2 [|v3 [|v4 rest]]]]; try discriminate; now injection Fact as <-.
Qed.

Definition seed md l p ptr :=
  let fr := lc_frame l in let f := lf_fn fr in
  needed f (lf_at fr) p /\ read_temp (lo_place (layout_of md) f) (lf_store fr) p P = Some (WPtr ptr) /\
  exists a n r al, 0 < n /\ access_res (lc_mem l) a (ptr_cap ptr) n r al = Some ok.

Lemma prior_body md ge l next p q ptr :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> lstep ge (layout_of md) l next -> lc_callers next = lc_callers l ->
  forward_window md (lc_frame next) p q ptr ->
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  (forward_window md fr p q ptr /\ forall h, occupies pm p P h -> lf_store (lc_frame next) h = lf_store fr h) \/
  (seed md l p ptr /\ read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr)).
Proof.
  intros V Plain Reads Env (state & Inv & _) Step Same.
  pose proof (needed_layout md V Plain Reads) as Layout.
  destruct Env as [G _]. subst md. set (lo := layout_of (ge_module ge)) in *.
  destruct Step as [lf ds m fuel s0 d s1 s2 s3 f pm L S Callers During W After| |];
    try solve [cbn [lc_callers] in Same; apply (f_equal (@length _)) in Same; simpl in Same; lia].
  inversion Inv as [g e st ls why pt cs ds0 m0 fuel0 D M Stack R Cov A]; subst.
  cbn [config_of frame_of with_store lc_frame lc_callers lc_mem lc_fuel lf_fn lf_at lf_store lf_doomed lf_locals] in *.
  unfold pm, f in *. pose proof (before needed lo _ _ _ _ _ _ _ Layout M R L A) as Early.
  pose proof (evaluate needed ge _ _ _ ls why _ _ m fuel _ _ _ Layout V M Stack Early Cov R) as Eval.
  destruct (follow _ _ _ _ _ Eval eq_refl S) as (state' & IR & Move).
  inversion Move; subst; cbn [c_callers c_frame c_mem c_fuel fr_env fr_at fr_fn placed lf_fn lf_store lf_at] in *;
    try solve [apply (f_equal (@length _)) in Callers; simpl in Callers; lia |
      apply (f_equal (@length _)) in H; simpl in H; apply (f_equal (@length _)) in Callers; simpl in Callers; lia].
  intros (Win & PIn & QIn & Reg & [off Slot] & Ghost & Out).
  cbn [placed fr_fn fr_at lf_fn lf_at lf_store] in *. fold lo in Win,Reg,Slot,Ghost,Out |- *. set (pl := lo_place lo g) in *.
  destruct H.
  1: { inversion R; subst. eapply False_ind. eapply arrival; eassumption. }
  1,3: left; assert (Carry : forall h, In h [pm_home pl p;pm_lower pl p;pm_home pl q] -> s3 h = st h) by (
    cbn [lost_before lost_during lost_after point_defs] in L,During,After,W;
    try (pose proof (block_start _ _ _ [] _ H eq_refl eq_refl _ _ _ Win) as Test;
      pose proof (proj1 (proj2 (incoming_facts _ _ _ _ _ Test)) _ H) as Phis;
      rewrite H in W;
      assert (End : loses nothing s2 s3) by (destruct from; [rewrite (no_poll _ _ _ _ _ _ Test) in After|]; exact After);
      clear After; rename End into After);
    intros h Hit; rewrite (loses_nothing _ _ After);
    try rewrite (phi_cells g _ pl p q _ _ _ _ (proj1 (find_block_in _ _ _ H)) (inventory _ _ _ Layout g M)
      (valid_function_temps _ _ V M) Phis H0 W h Hit);
    try rewrite (proj2 W h) by (intros d k Member [Bad|Diff]; [contradiction|elim Diff; apply H0; simpl; tauto]);
    now rewrite (loses_nothing _ _ During), (loses_nothing _ _ L));
    split; [split; [|unfold read_temp in Out; rewrite !Carry in Out by (simpl; tauto);
      exact (conj PIn (conj QIn (conj Reg (conj (ex_intro _ off Slot) (conj Ghost Out))))) ]|intros h [->|[_ ->]]; apply Carry; simpl; tauto].
  1: { exact (block_start _ _ _ [] _ H eq_refl eq_refl _ _ _ Win). }
  1: { inversion R as [| |blk k ins Found Reachable Suffix Bound Scope]; subst.
       pose proof (proj1 (find_block_in _ _ _ Found)) as Member.
       destruct (proj2 (proj2 (incoming_facts _ _ _ _ _ Win)) blk t Member H eq_refl) as [_ Test].
       exists blk,(b_insts blk). split; [exact Found|]. split; [now rewrite app_nil_r|exact Test]. }
  destruct (before_window _ _ _ _ _ _ _ _ _ R Win) as [Start|[Keep Old]].
  - right. pose proof (seed_call _ _ _ Start) as Call.
    destruct (check_form _ _ _ Start) as (o & args & fa & -> & Op & Fact & Name & Src & Pos).
    destruct (checked_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Op Fact Name Src S) as (x & Input & Pass & Output).
    cbn [c_frame fr_env] in Output. cbn [point_defs inst_temp_defs map fst] in W,H0.
    assert (QI : In (q,Syntax.A) (pm_temps pl)) by (unfold pl; now rewrite (inventory _ _ _ Layout g M)).
    assert (Read : read_temp pl s2 q Syntax.A = Some (WPtr x)) by (rewrite (proj1 W q _ QI (or_introl (or_introl eq_refl))); exact Output).
    unfold read_temp in Out,Read. rewrite (loses_nothing _ _ After) in Out.
    assert (Eq : Some (WPtr x) = Some (WPtr ptr)) by (etransitivity; [symmetry; exact Read|exact Out]). injection Eq as ->.
    assert (InputP : read_temp pl st p P = Some (WPtr ptr)).
    { rewrite (pointer_view _ _ _ _ V M PIn) in Input. fold lo pl in Input.
      unfold read_temp in Input. now rewrite !L in Input by (intros [Bad _]; congruence). }
    split; [split; [apply operand; exact (Invariant.check_fact_uses _ _ _ Fact Src)|split; [exact InputP|]]|].
    { unfold Coverage.check_passes in Pass. do 4 eexists. split; [|exact Pass]. lia. }
    assert (Saved : forall h, h = pm_home pl p \/ h = HSlot off -> s3 h = st h).
    { intros h Hit. rewrite (loses_nothing _ _ After), (proj2 W h), During, L;
        try solve [reflexivity|intros [Bad _]; congruence|intros [Bad _]; now apply Bad].
      intros d k Member Def. assert (Eq : q = d).
      { destruct Def as [[Eq|[]]|Diff]; [exact Eq|]. destruct (name_eqb q d) eqn:E; [now apply name_eqb_true|].
        apply name_eqb_false in E. elim Diff. apply H0. simpl; tauto. }
      subst d. unfold pl in Member. rewrite (inventory _ _ _ Layout g M) in Member.
      rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V M) Member QIn).
      unfold occupies. fold pl. rewrite Ghost. destruct Hit; intuition congruence. }
    unfold read_temp in InputP |- *. now rewrite !Saved by (fold pl; auto).
  - left. assert (Call : inst_call i = RCallNone) by (unfold passes in Keep; destruct (inst_call i); auto; now rewrite andb_false_r in Keep).
    assert (Copy : copies_lower pl (pm_lower pl p) i = true -> s2 (pm_lower pl p) = s1 (pm_lower pl p)).
    { intro Test. destruct i; try discriminate. destruct lower as [|v]; try discriminate. destruct v as [src| |]; try discriminate.
      cbn [copies_lower] in Test. rewrite !andb_true_iff in Test. destruct Test as [[Src Dst] _].
      apply same_home_eq in Src,Dst.
      inversion R as [| |blk k ins F Reachable K Bound Scope]; subst.
      pose proof (proj1 (find_block_in _ _ _ F)) as Block.
      pose proof (nth_error_In _ _ (proj1 (Invariant.skipn_cons _ _ _ _ _ K))) as Here.
      pose proof (proj1 (proj2 (block_checks _ _ _ V M Block))) as U.
      apply forallb_forall with (x:=Flight d o args (LowerOf (Tmp src))) in U; [|exact Here].
      cbn [valid_inst] in U. apply andb_true_iff in U as [_ U]. cbn [valid_use] in U.
      destruct (lookup src (temp_defs g)) as [cls|] eqn:Class; try discriminate. destruct cls; try discriminate.
      assert (DI : In (d,P) (pm_temps pl)).
      { unfold pl. rewrite (inventory _ _ _ Layout g M). apply inventory_in. apply in_or_app. right.
        apply in_flat_map. exists blk. split; auto. apply in_or_app. right. apply in_flat_map.
        exists (Flight d o args (LowerOf (Tmp src))). split; [exact Here|now left]. }
      destruct (flight_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S) as (a & b & cap & Input & Output).
      destruct (lookup_some_in _ _ _ _ Class) as (n & Eq & SI). apply name_eqb_true in Eq. subst n.
      rewrite (pointer_view _ _ _ _ V M (inventory_in g _ SI)) in Input.
      pose proof (proj1 W d P DI (or_introl (or_introl eq_refl))) as Read. cbn [c_frame fr_env] in Output.
      rewrite Output in Read. rewrite Dst,(lower_read _ _ _ _ _ Read),<-Dst,Src,During; [symmetry; eapply lower_read; exact Input|].
      cbn [lost_during lo layout_of allocated_layout lo_during]. intuition congruence. }
    assert (Saved : forall h, In h [pm_home pl p;pm_lower pl p;pm_home pl q] -> s3 h = st h).
    { intros h Hit. rewrite (loses_nothing _ _ After), (unchanged _ _ _ _ _ _ _ _ Keep Copy H0 W h Hit), During, L;
        try reflexivity; cbn [lost_before lost_during lo layout_of allocated_layout lo_before lo_during]; intuition congruence. }
    split; [|intros h [->|[_ ->]]; apply Saved; simpl; auto]. split; [exact Old|]. split; [exact PIn|]. split; [exact QIn|].
    split; [exact Reg|]. split; [now exists off|]. split; [exact Ghost|].
    unfold read_temp in Out |- *. now rewrite Saved in Out by (simpl; auto).
Qed.

Lemma prior w md ge c l next p q ptr :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> lstep ge (layout_of md) l next -> lc_callers next = lc_callers l ->
  forward_window md (lc_frame next) p q ptr ->
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  (forward_window md fr p q ptr /\ forall h, occupies pm p P h -> lf_store (lc_frame next) h = lf_store fr h) \/
  (seed md l p ptr /\ read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr)).
Proof.
  intros V P R G Ready Path.
  exact (prior_body md ge l next p q ptr V P R G
    (reached_body _ _ _ _ V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Path)).
Qed.

(** A fragment may contain the check itself. In that case we recover
    the pointer at the check, when the IR still needs it. Otherwise
    the previous fragment already supplied the address and root. *)
Lemma trace_body md ge l next results p q ptr :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> local_path ge (layout_of md) results l next ->
  forward_window md (lc_frame next) p q ptr ->
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  (forward_window md fr p q ptr /\ forall h, occupies pm p P h -> lf_store (lc_frame next) h = lf_store fr h) \/
  ((exists mid, local_path ge (layout_of md) results l mid /\ seed md mid p ptr) /\
    read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr)).
Proof.
  intros V Plain Reads Env Reach Steps. revert Reach.
  induction Steps as [x y (Step & Same & Regions & Defs)|x|x y z First IH Last JH]; intros Reach Win.
  - destruct (prior_body _ _ _ _ _ _ _ V Plain Reads Env Reach Step Same Win) as [Old|[Input Read]].
    + now left.
    + right. split; [exists x; split; [apply rt_refl|exact Input]|exact Read].
  - left; auto.
  - destruct (carry_path_body _ _ _ _ _ V Plain Reads Env Reach First) as (Mid & Fn & _).
    specialize (JH Mid Win). cbn zeta in JH. rewrite Fn in JH.
    destruct JH as [[Earlier Keep]|[[a [Prefix Check]] Read]].
    + destruct (IH Reach Earlier) as [[Old Eq]|[Origin Read]].
      * left. split; [exact Old|]. intros h Hit. now rewrite (Keep h Hit),(Eq h Hit).
      * right. split; [exact Origin|]. unfold read_temp in Read |- *.
        now rewrite !Keep by (unfold occupies; auto).
    + right. split; [exists a; split; [eapply rt_trans; eassumption|exact Check]|exact Read].
Qed.

Lemma trace w md ge c l next results p q ptr :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge (layout_of md) results l next ->
  forward_window md (lc_frame next) p q ptr ->
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  (forward_window md fr p q ptr /\ forall h, occupies pm p P h -> lf_store (lc_frame next) h = lf_store fr h) \/
  ((exists mid, local_path ge (layout_of md) results l mid /\ seed md mid p ptr) /\
    read_temp pm (lf_store (lc_frame next)) p P = Some (WPtr ptr)).
Proof.
  intros V P R G Ready Path.
  exact (trace_body md ge l next results p q ptr V P R G
    (reached_body _ _ _ _ V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Path)).
Qed.

(** The caller resumes immediately after the call that suspended it.
    No check from before the call can authorize a reuse here. *)
Lemma caller_cut_body md fr caller pd cs m fuel :
  body_history md (mkLConfig fr ((caller,pd)::cs) m fuel) ->
  vacant (lf_fn caller) (lf_at caller).
Proof.
  intros (state & Inv & _).
  destruct caller as [g st ls why pt]. cbn [lf_fn lf_at].
  inversion Inv as [f e s locals bad point cs0 ds mem t D M Stack R Cov A]; subst.
  cbn [callers_of frame_of map fst snd lf_fn lf_at lf_store lf_locals lf_doomed] in Stack.
  inversion Stack; subst. match goal with Site : call_site _ _ _ _ _ |- _ => inversion Site; subst end.
  eapply helper_cut; [eassumption|]. destruct i; contradiction || discriminate.
Qed.

Lemma caller_cut_member md ge c fr caller pd cs m fuel :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c (mkLConfig fr ((caller,pd)::cs) m fuel) ->
  vacant (lf_fn caller) (lf_at caller).
Proof.
  intros V P R G M Path. exact (caller_cut_body _ _ _ _ _ _ _ (reached_body _ _ _ _ V P R G M Path)).
Qed.

Lemma caller_cut w md ge c fr caller pd cs m fuel :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c (mkLConfig fr ((caller,pd)::cs) m fuel) ->
  vacant (lf_fn caller) (lf_at caller).
Proof.
  intros V P R G Ready.
  exact (caller_cut_member md ge c fr caller pd cs m fuel V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.
