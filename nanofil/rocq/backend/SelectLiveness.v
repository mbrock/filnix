(** Which pointers must survive a sequence of instructions? If a
    later instruction needs a pointer that the sequence did not
    define, the function already needed it at the start. We use the
    register allocator's proof to show that both reads agree. *)

From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import Abi Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage
  LocatedSlots LocatedSharedCaps LocatedTyped Gimso SelectRep SelectDriver.
From Backend Require SelectRuntime OpenIR OpenLocated.
Import ListNotations.

(** The starting call gives us the argument values and the assignment
    of those values to registers and stack slots. The path relation
    fixes the environment and which outside steps the call can take. *)
Definition reached_by (paths : lconfig -> lconfig -> Prop) md c l := exists fuel initial first,
  (fuel < 0)%Z /\ starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel initial first /\
  paths first l.

Definition reached md ge := reached_by (OpenLocated.open_lreachable LinkedIR.E_boundary ge (layout_of md)) md.

Lemma append_core ge lo first l next : OpenLocated.open_lreachable LinkedIR.E_boundary ge lo first l ->
  lreachable ge lo l next -> OpenLocated.open_lreachable LinkedIR.E_boundary ge lo first next.
Proof. intros Run Tail. eapply rt_trans; [exact Run|now apply OpenLocated.lift_run]. Qed.

Lemma needed_layout md : validated md -> plain_module md -> no_dropped_reads md ->
  live_layout md (layout_of md) needed.
Proof.
  intros V Plain Reads. pose proof (frame_writes md V Plain Reads) as W.
  apply (allocated_live md V (calls_covered md V Plain Reads) (fun g => valid_function_temps md g V)
    (writes_covered md V Plain Reads) (slot_aliases_from_cuts md V Plain W)).
  apply (shared_values_from_overlap md V Plain).
  exact (fun g pl rc dst x y => coexist_overlap md g pl rc dst x y V W).
Qed.

Lemma reached_live_member md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> reached md ge c l ->
  exists state, LocatedLive.invariant needed (layout_of md) md state l /\
    (forall d, step_rel ge state d -> let fr := c_frame d in active_history md (fr_fn fr) (fr_at fr) (fr_env fr)) /\
    exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
      OpenIR.open_reachable LinkedIR.E_boundary ge init state.
Proof.
  intros V Plain Reads [G _] Ready (z & init & first & _ & Start & Path).
  rename Ready into M.
  destruct (OpenLocated.open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ G M Start _ Path) as (state & Run & Link).
  exists state. split; [exact Link|]. split.
  2: now exists z,init,first.
  intros d S. destruct Start as (fr & st & Frame & _ & -> & _).
  exact (proj2 (track_step _ _ _ _ V Plain G S (OpenLocated.open_history _ _ _ _ _ _ _ _ _ V Plain G M Frame Run))).
Qed.

Lemma reached_live w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> reached md ge c l ->
  exists state, LocatedLive.invariant needed (layout_of md) md state l /\
    (forall d, step_rel ge state d -> let fr := c_frame d in active_history md (fr_fn fr) (fr_at fr) (fr_env fr)) /\
    exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
      OpenIR.open_reachable LinkedIR.E_boundary ge init state.
Proof.
  intros V P R G Ready.
  exact (reached_live_member md ge c l V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.

Theorem reached_ready w md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> SelectRuntime.ready w md c -> reached md ge c l ->
  In (IFunc (lf_fn (lc_frame l))) md /\ exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l)).
Proof.
  intros V Plain Reads Env Ready Reach.
  destruct (reached_live _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Link & _).
  inversion Link; subst. split; [assumption|eexists; eassumption].
Qed.

Lemma pointer_view md f st n : validated md -> In (IFunc f) md -> In (n,P) (function_temps f) ->
  let pm := lo_place (layout_of md) f in lookup n (view pm st) = read_temp pm st n P.
Proof.
  intros V Member Class pm. apply view_read.
  - unfold pm,layout_of. rewrite allocated_inventory. exact (in_map fst _ _ Class).
  - intros k K. unfold pm,layout_of in K. rewrite allocated_inventory in K.
    now rewrite (unique_class _ _ _ _ (valid_function_temps _ _ V Member) K Class).
Qed.

(** A variadic adapter can bind different words from those it saves
    in the [[snapshot]]. Once the body starts, either entry supplies
    the same agreement on live names and the history of their writes. *)
Definition body_history md l := exists state,
  LocatedLive.invariant needed (layout_of md) md state l /\ tracked md state.

Lemma reached_body md ge c l : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> In (IFunc (call_function c)) md -> reached md ge c l -> body_history md l.
Proof.
  intros V Plain Reads Env M Path.
  destruct (reached_live_member _ _ _ _ V Plain Reads Env M Path) as
    (state & Link & _ & fuel & init & first & (fr & st & Frame & _ & -> & _) & Run).
  exists state. split; [exact Link|].
  exact (OpenLocated.open_history _ _ _ _ _ _ _ _ _ V Plain (proj1 Env) M Frame Run).
Qed.

(** An integer can look like a pointer if a stack slot still holds
    the [[lower]] of an old pointer. We check that the function
    declared the temporary as a pointer before we follow it. *)
Theorem carry_pointer_body md ge l next :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> lstep ge lo l next -> lc_callers next = lc_callers l ->
  lf_fn last = f /\ forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (point_defs f (lf_at fr)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V Plain Reads Env (state & Inv & Past) Step Same. subst last f fr lo.
  pose proof (needed_layout md V Plain Reads) as Layout.
  destruct Env as [G _]. subst md. set (lo := layout_of (ge_module ge)) in *.
  destruct Step as [lf ds m fuel s0 d s1 s2 s3 f pm L S Callers During W After| |];
    try solve [cbn [lc_callers] in Same; apply (f_equal (@length _)) in Same; simpl in Same; lia].
  inversion Inv as [g e st ls why pt cs ds0 m0 fuel0 D M Stack R Cov A]; subst.
  cbn [config_of frame_of with_store lc_frame lc_callers lc_mem lc_fuel lf_fn lf_at lf_store lf_doomed lf_locals] in *.
  unfold pm, f in *. pose proof (before needed lo _ _ _ _ _ _ _ Layout M R L A) as Early.
  pose proof (evaluate needed ge _ _ _ ls why _ _ m fuel _ _ _ Layout V M Stack Early Cov R) as Eval.
  destruct (follow _ _ _ _ _ Eval eq_refl S) as (state' & IR & Move).
  pose proof (proj2 (track_step _ _ _ _ V Plain eq_refl IR Past)) as History.
  inversion Move; subst; cbn [c_callers c_frame c_mem c_fuel fr_env fr_at fr_fn placed lf_fn lf_store lf_at] in *;
    try solve [apply (f_equal (@length _)) in Callers; simpl in Callers; lia |
      apply (f_equal (@length _)) in H; simpl in H; apply (f_equal (@length _)) in Callers; simpl in Callers; lia].
  split; [reflexivity|]. intros n Live Class Old.
  assert (Defs : point_defs g pt = defs) by (destruct H; simpl; try reflexivity; now rewrite H).
  rewrite Defs in Old.
  assert (Prev : needed g pt n) by (eapply carry; eassumption).
  split; [exact Prev|].
  pose proof (needed_ready _ _ _ _ V M (Plain g M) Live _ H1) as Bound.
  pose proof (needed_ready _ _ _ _ V M (Plain g M) Prev _ R) as Earlier.
  rewrite Defs in W.
  assert (Done : agree (kept needed g pt0 (extend D0 defs)) e' (view (lo_place lo g) s3)).
  { intros a N. rewrite (OpenLocated.tracked_write _ V Plain Reads _ _ _ _ _ _ _ _ _ _ _ M R H History H2 H3 H0 During W a N).
    symmetry. apply view_kept. intros k I h O. apply After.
    exact (poll _ _ _ Layout _ _ _ _ _ _ M R H (proj2 N) k I h O). }
  unfold lo. rewrite <- (pointer_view _ _ s3 n V M Class), <- (pointer_view _ _ st n V M Class). fold lo.
  rewrite <- (Done n (conj Bound Live)), <- (A n (conj Earlier Prev)), (Early n (conj Earlier Prev)).
  rewrite (H3 n), (H0 n Old); [reflexivity|]. left. split; [destruct Bound; tauto|exact Prev].
Qed.

Theorem carry_pointer_member md ge c l next :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> lstep ge lo l next -> lc_callers next = lc_callers l ->
  lf_fn last = f /\ forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (point_defs f (lf_at fr)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V P R G M Path.
  exact (carry_pointer_body _ _ _ _ V P R G (reached_body _ _ _ _ V P R G M Path)).
Qed.

Theorem carry_pointer w md ge c l next :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> lstep ge lo l next -> lc_callers next = lc_callers l ->
  lf_fn last = f /\ forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (point_defs f (lf_at fr)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V P R G Ready.
  exact (carry_pointer_member md ge c l next V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.

(** A scalar return may overwrite a scratch register and the result's
    own home. The allocator preserves both halves of each pointer that
    the caller still needs after the call. *)
Theorem return_pointer_body md ge l next :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> lstep ge (layout_of md) l next ->
  forall caller pd, lc_callers l = (caller,pd) :: lc_callers next ->
  let f := lf_fn caller in let pm := lo_place (layout_of md) f in
  forall n, needed f (lf_at caller) n -> In (n,P) (function_temps f) ->
    ~ In n (Single.result_names (pd_res pd)) ->
    read_temp pm (lf_store (lc_frame next)) n P = read_temp pm (lf_store caller) n P.
Proof.
  intros V Plain Reads Env (state & Inv & Tracked) Step caller pd Same.
  pose proof (needed_layout md V Plain Reads) as Layout.
  assert (History : forall d, step_rel ge state d -> let fr := c_frame d in active_history md (fr_fn fr) (fr_at fr) (fr_env fr))
    by (intros d S; exact (proj2 (track_step _ _ _ _ V Plain (proj1 Env) S Tracked))).
  destruct Env as [G _]. subst md. set (lo := layout_of (ge_module ge)) in *.
  destruct Step as [| |lf saved result ds m fuel d s1 s2 pm S Callers L W];
    try solve [cbn [lc_callers] in Same; apply (f_equal (@length _)) in Same; simpl in Same; lia].
  cbn [lc_callers] in Same. injection Same as -> ->.
  inversion Inv as [g e st ls why pt cs ds0 m0 fuel0 D M Stack R Cov A]; subst.
  destruct caller as [fn store0 locals doom point0].
  cbn [config_of frame_of with_store lc_frame lc_callers lc_mem lc_fuel lf_fn lf_at lf_store lf_doomed lf_locals] in *.
  unfold pm in *. pose proof (evaluate needed ge _ _ _ ls why _ _ m fuel _ _ _ Layout V M Stack A Cov R) as Eval.
  destruct (follow _ _ _ _ _ Eval eq_refl S) as (state' & IR & Move). specialize (History _ IR).
  inversion Move; subst; cbn [c_callers c_frame c_mem c_fuel fr_env fr_at fr_fn placed lf_fn lf_store lf_at] in *;
    try solve [apply (f_equal (@length _)) in Callers; simpl in Callers; lia |
      apply (f_equal (@length _)) in H; simpl in H; apply (f_equal (@length _)) in Callers; simpl in Callers; lia].
  intros n Live Class Old.
  assert (Done : agree (kept needed fn point0 (extend D0 defs)) e' (view (lo_place lo fn) s2)).
  { inversion H11; subst.
    eapply (OpenLocated.tracked_write _ V Plain Reads _ _ _ _ _ _ _ _ _ _ _ H7 H0 (instr _ _ _ _ _) History);
      try rewrite H; eauto.
    destruct i; try contradiction; intros h Not; apply L; intro Scratch; apply Not;
      split; [discriminate|exact Scratch|discriminate|exact Scratch]. }
  pose proof (needed_ready _ _ _ _ V H7 (Plain fn H7) Live _ H13) as Bound.
  unfold lo. rewrite <- (pointer_view _ _ s2 n V H7 Class), <- (pointer_view _ _ store0 n V H7 Class). fold lo.
  rewrite <- (Done n (conj Bound Live)), (H15 n), (H12 n Old); [reflexivity|].
  left. split; [destruct Bound; tauto|]. inversion H11; subst.
  eapply carry; [exact H0|apply instr|exact Live|]. rewrite H. exact Old.
Qed.

Theorem return_pointer_member md ge c l next :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> lstep ge (layout_of md) l next ->
  forall caller pd, lc_callers l = (caller,pd) :: lc_callers next ->
  let f := lf_fn caller in let pm := lo_place (layout_of md) f in
  forall n, needed f (lf_at caller) n -> In (n,P) (function_temps f) ->
    ~ In n (Single.result_names (pd_res pd)) ->
    read_temp pm (lf_store (lc_frame next)) n P = read_temp pm (lf_store caller) n P.
Proof.
  intros V P R G M Path. exact (return_pointer_body _ _ _ _ V P R G (reached_body _ _ _ _ V P R G M Path)).
Qed.

Theorem return_pointer w md ge c l next :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> lstep ge (layout_of md) l next ->
  forall caller pd, lc_callers l = (caller,pd) :: lc_callers next ->
  let f := lf_fn caller in let pm := lo_place (layout_of md) f in
  forall n, needed f (lf_at caller) n -> In (n,P) (function_temps f) ->
    ~ In n (Single.result_names (pd_res pd)) ->
    read_temp pm (lf_store (lc_frame next)) n P = read_temp pm (lf_store caller) n P.
Proof.
  intros V P R G Ready.
  exact (return_pointer_member md ge c l next V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.

(** A fused instruction can cover several IR steps. The family names
    the pointer results it supplies itself. For every other pointer,
    we follow the steps backwards to the start of the fragment. *)
Definition local_path ge lo (results : list name) := clos_refl_trans lconfig (fun l next =>
  lstep ge lo l next /\ lc_callers next = lc_callers l /\
  m_regions (lc_mem next) = m_regions (lc_mem l) /\
  forall n, In (n,P) (function_temps (lf_fn (lc_frame l))) ->
    In n (point_defs (lf_fn (lc_frame l)) (lf_at (lc_frame l))) ->
    forall d, pm_lower (lo_place lo (lf_fn (lc_frame l))) n = HSlot d -> In n results).

Lemma local_prefix ge lo results l next : local_path ge lo [] l next -> local_path ge lo results l next.
Proof.
  intro Path. induction Path as [x y (Step & CS & Regions & Def)|x|x y z _ A _ B].
  - apply rt_step. split; [exact Step|]. split; [exact CS|]. split; [exact Regions|].
    intros n T D off L. now destruct (Def n T D off L).
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma local_run ge lo results l next : local_path ge lo results l next -> lreachable ge lo l next.
Proof.
  intro Path. induction Path as [x y [Step _]|x|x y z _ A _ B].
  - now apply rt_step.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

(** A location marker changes neither the value of a pointer nor
    its slot. We can skip any number of markers between two reads. *)
Lemma local_locations ge lo results f st locals cs b locs rest j m fuel : Fuse.prepared_insts locs = [] ->
  local_path ge lo results (mkLConfig (mkLFrame f st locals None (Exec b (locs ++ rest) j)) cs m fuel)
    (mkLConfig (mkLFrame f st locals None (Exec b rest j)) cs m fuel).
Proof.
  induction locs as [|i locs IH]; intro Empty; [apply rt_refl|]. destruct i; try discriminate.
  eapply rt_trans; [|exact (IH Empty)]. apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros n _ []]]].
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
    (c':=config_of lo (mkLConfig (mkLFrame f st locals None (Exec b (locs ++ rest) j)) cs m fuel));
    try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split; [|intros; reflexivity]. intros n k Member [Bad|Bad]; [contradiction|exfalso; apply Bad; reflexivity].
Qed.

Theorem carry_path_body md ge l next results :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  body_history md l -> local_path ge lo results l next ->
  body_history md next /\ lf_fn (lc_frame next) = lf_fn (lc_frame l) /\
  forall n, needed (lf_fn (lc_frame next)) (lf_at (lc_frame next)) n ->
    In (n,P) (function_temps (lf_fn (lc_frame next))) -> ~ In n results ->
    forall d, pm_lower (lo_place lo (lf_fn (lc_frame next))) n = HSlot d ->
    needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n /\
    read_temp (lo_place lo (lf_fn (lc_frame next))) (lf_store (lc_frame next)) n P =
    read_temp (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l)) n P.
Proof.
  intros lo V Plain Reads Env Reach Path. revert Reach.
  induction Path as [x y (Step & Same & _ & Defs)|x|x y z _ First _ Last]; intro Reach.
  - destruct (carry_pointer_body _ _ _ _ V Plain Reads Env Reach Step Same) as [Fn Keep].
    split.
    + destruct Reach as (state & Inv & Past). destruct Env as [G _]. subst md.
      destruct (OpenLocated.open_simulate LinkedIR.E_boundary ge state x y V Plain Reads Past Inv
        (OpenLocated.located_core _ _ _ _ _ Step)) as (d & Move & Link).
      exists d. split; [exact Link|exact (OpenLocated.open_track _ _ _ _ _ V Plain eq_refl Move Past)].
    + split; [exact Fn|]. rewrite Fn. intros n Need N Skip d Slot. apply Keep; auto.
      intro Written. exact (Skip (Defs n N Written d Slot)).
  - auto.
  - destruct (First Reach) as (Mid & Fn & A). destruct (Last Mid) as (End & Eq & B).
    split; [exact End|]. split; [congruence|]. intros n Need N Skip d Slot.
    destruct (B n Need N Skip d Slot) as [Earlier Same]. rewrite Eq in N,Slot.
    destruct (A n Earlier N Skip d Slot) as [Old Cell]. split; [exact Old|now rewrite Same,Cell].
Qed.

Theorem carry_path_member md ge c l next results :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  In (IFunc (call_function c)) md -> reached md ge c l -> local_path ge lo results l next ->
  reached md ge c next /\ lf_fn (lc_frame next) = lf_fn (lc_frame l) /\
  forall n, needed (lf_fn (lc_frame next)) (lf_at (lc_frame next)) n ->
    In (n,P) (function_temps (lf_fn (lc_frame next))) -> ~ In n results ->
    forall d, pm_lower (lo_place lo (lf_fn (lc_frame next))) n = HSlot d ->
    needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n /\
    read_temp (lo_place lo (lf_fn (lc_frame next))) (lf_store (lc_frame next)) n P =
    read_temp (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l)) n P.
Proof.
  intros lo V P R G M Path Steps. split.
  - destruct Path as (fuel & init & first & Neg & Start & Run).
    exists fuel,init,first. exact (conj Neg (conj Start (append_core _ _ _ _ _ Run (local_run _ _ _ _ _ Steps)))).
  - exact (proj2 (carry_path_body _ _ _ _ _ V P R G (reached_body _ _ _ _ V P R G M Path) Steps)).
Qed.

Theorem carry_path w md ge c l next results :
  let lo := layout_of md in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> local_path ge lo results l next ->
  reached md ge c next /\ lf_fn (lc_frame next) = lf_fn (lc_frame l) /\
  forall n, needed (lf_fn (lc_frame next)) (lf_at (lc_frame next)) n ->
    In (n,P) (function_temps (lf_fn (lc_frame next))) -> ~ In n results ->
    forall d, pm_lower (lo_place lo (lf_fn (lc_frame next))) n = HSlot d ->
    needed (lf_fn (lc_frame l)) (lf_at (lc_frame l)) n /\
    read_temp (lo_place lo (lf_fn (lc_frame next))) (lf_store (lc_frame next)) n P =
    read_temp (lo_place lo (lf_fn (lc_frame l))) (lf_store (lc_frame l)) n P.
Proof.
  intros lo V P R G Ready.
  exact (carry_path_member md ge c l next results V P R G (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready)))).
Qed.
