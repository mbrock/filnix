(** A validated caller cannot report an [[unchecked]] error after an
    [[external-call|outside call]], even if the callee freed an object
    that the caller checked earlier. The caller's [[evidence]] does not
    cross the call, and the machine clears the [[doomed]] flag on return.
    The call rules already preserve object identity and runtime readiness,
    so the proof needs no extra condition on the registry's contracts.

    A contract violation can still stop the machine. This theorem says
    nothing about accesses the outside callee itself makes. *)

From Stdlib Require Import String ZArith List Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Runtime Ops Semantics Machine Validate
  Dominance Interval Sites Coverage Walk Steps Invariant Persistence Identity Single Evidence
  Chain Renew Guard Doomed Soundness ExternalCalls ExternalMachine.
Import ListNotations.
Local Open Scope Z_scope.

Module ExternalSound (R : Runtime) (M : ExternalMachineSig R).
Module D := Doom R.

(** ## A failed early check survives core steps

    A [[check_ahead]] can fail before the program reaches the access
    that needs it. Core steps preserve the reason for the pending trap.
    An outside return resumes an undoomed frame. *)

Section Runs.
Variable world : Type.
Variable registry : name -> option (contract world).
Variable ge : genv.
Variable md : module.

(** Only running states have an instruction left to justify. *)
Local Definition pending_safe (st : M.state world) :=
  match st with M.Running ms _ => dinv ge md (fst ms) | M.Stopped _ _ _ => True end.

(** The two instances of the core machine have distinct step constructors. *)
Local Lemma doom_step ms ms' : M.P.I.RM.mstep ge ms ms' -> D.S.ID.RM.mstep ge ms ms'.
Proof.
  intros H. destruct H; [eapply D.S.ID.RM.mstep_next | eapply D.S.ID.RM.mstep_alloc |
    eapply D.S.ID.RM.mstep_safepoint]; eauto.
Qed.

(** Each core step needs the evidence and single-definition invariants
    at its source to justify a pending trap at its destination. *)
Local Lemma run_pending st trace last :
  checked_module md -> ge_module ge = md -> ge_free ge = R.free ->
  M.run registry ge st trace last -> M.state_ready world st ->
  M.evidence_inv world ge md st -> M.single_inv world ge md st ->
  pending_safe st -> pending_safe last.
Proof.
  intros Hmd Hge Hfree H. induction H; intros Hr Hi Hs Hd; [exact Hd|].
  apply IHrun.
  - exact (M.step_ready world _ _ _ _ _ Hfree H Hr).
  - exact (M.step_inv world _ _ _ _ _ _ Hge Hmd H Hr Hi).
  - exact (M.step_sinv world _ _ _ _ _ _ Hge Hmd Hfree H Hr Hs).
  - destruct H; try exact I.
    + exact (D.mstep_dinv _ _ _ _ Hmd Hfree Hr (doom_step _ _ H) Hs Hi Hd).
    + intros Hbad. contradiction Hbad. reflexivity.
Qed.

(** ## What the validator knew at this instruction

    The core soundness theorem starts from a run without outside calls.
    We use its local instruction proofs instead, starting from the facts
    that the labelled machine preserves. *)

Section Point.
Variable c : config.
Variable s : R.state.
Hypothesis Hmd : checked_module md.
Hypothesis Hrdy : R.ready s (c_mem c).
Hypothesis Hinv : M.P.I.inv ge md (c,s).
Hypothesis Hsingle : sinv ge md c.
Hypothesis Hd : fr_doomed (c_frame c) = None.
Variable l : name.
Variable i : inst.
Variable rest : list inst.
Variable j : jump.
Hypothesis Ha : fr_at (c_frame c) = Exec l (i :: rest) j.

(** For a raw access the evidence either suffices on its own or names
    two bounds whose hull covers the access. *)
Local Lemma access_checked why :
  ge_free ge = R.free ->
  (raw_access i <> None \/ exists r cl args, i = RawCall r cl args) ->
  inst_step ge (c_frame c) (c_mem c) i <> Some (IStop (Unchecked why)).
Proof.
  intros Free Hi.
  destruct (M.P.access_not_unchecked _ _ _ _ _ _ _ _ why Free Hinv Hrdy Hd Ha Hi)
    as [Hn | (b & k & live & fa & q & Hb & Hk & Hl & Hdom & Hfa & Hh)]; [exact Hn|].
  destruct Hsingle as [[Hsh Hsc] _]. destruct Hsc as [Hsc | Hsc]; [congruence|].
  destruct Hsh as [Hinf Hsh]. rewrite Ha in Hsh. destruct Hsh as [Hr _].
  destruct (skipn_cons _ _ _ _ _ (eq_sym Hk)) as (_ & _ & Hlen).
  assert (Hpt : point_site (fr_fn (c_frame c)) (fr_at (c_frame c)) = Some (l, Z.of_nat k))
    by (rewrite Ha, Hk; apply point_site_exec; [exact Hb | lia]).
  destruct (fn_src_cases md (fr_fn (c_frame c))) as [[_ E] | [_ E]]; rewrite E in Hh; cbn [s_once] in Hh.
  - rewrite hull_covered_nil in Hh. discriminate Hh.
  - exact (hull_access_not_unchecked ge md (c_frame c) (c_mem c) l (Z.of_nat k) Hmd Hinf Hr
      (scope_plain_of _ _ _ Hsc) Hpt i q fa live why (R.address_space _ _ Hrdy) Hl (Hdom Hr) Hfa Hh).
Qed.

(** A renewal or guard cannot be the second half of a check and access
    pair. The validator must have visited the instruction itself. *)
Local Lemma accepted :
  raw_access i = None -> (forall r cl args, i <> RawCall r cl args) -> (forall q, i <> Touch q) ->
  exists b k live out,
    In (IFunc (fr_fn (c_frame c))) md /\ is_reachable (fn_doms (fr_fn (c_frame c))) l = true /\
    scope_holds ge (c_frame c) (c_mem c) /\
    point_site (fr_fn (c_frame c)) (fr_at (c_frame c)) = Some (l, Z.of_nat k) /\
    find_block l (fn_blocks (fr_fn (c_frame c))) = Some b /\ nth_error (b_insts b) k = Some i /\
    checked_inst_rest (fn_src md (fr_fn (c_frame c))) i rest live = Some out.
Proof.
  intros Hra Hrc Hrt. destruct Hinv as [(Hinf & _ & Hpo) _].
  simpl in Hinf, Hpo. destruct Hpo as [Hd0 | Hpo]; [congruence|].
  destruct (M.P.I.point_ok_exec_inv _ _ _ _ _ _ _ Hpo Ha) as (_ & b & out & k & _ & Hb & _ & _ & Hk & Hat).
  destruct Hat as [(live & Hw & _ & _) | (access & rest' & live' & E & _ & _ & Hpc)].
  2: { injection E as <- _. exfalso.
       destruct Hpc as [(fb & pre & [Hcov | E'] & _) | (_ & r & q & args & p & E' & _)].
       - unfold covered_access in Hcov. rewrite Hra in Hcov. discriminate Hcov.
       - exact (Hrt _ E').
       - exact (Hrc _ _ _ E'). }
  destruct (walks_cons _ _ _ _ _ Hw) as (rest' & live' & Hc & _).
  destruct Hsingle as [[Hsh Hsc] _]. destruct Hsc as [Hsc | Hsc]; [congruence|].
  unfold shaped in Hsh. cbv zeta in Hsh. rewrite Ha in Hsh. destruct Hsh as (_ & Hr & _).
  destruct (skipn_cons _ _ _ _ _ (eq_sym Hk)) as (Hnth & _ & Hlen).
  exists b, k, live, (rest', live'). split; [exact Hinf|]. split; [exact Hr|].
  split; [exact Hsc|]. split; [|auto].
  rewrite Ha, Hk. apply point_site_exec; [exact Hb | lia].
Qed.

(** Each reuse form names the bounds it inherits from earlier checks.
    A half check also needs the fact that freed objects have empty bounds. *)
Local Lemma reuse_checked why : reuse_form i ->
  inst_step ge (c_frame c) (c_mem c) i <> Some (IStop (Unchecked why)).
Proof.
  intros Hi Hst. destruct (reuse_shape _ _ _ _ _ Hi Hst) as (q & o & args & E & Ho).
  destruct (accepted ltac:(rewrite E; destruct Ho as [(? & ? & ? & ? & ? & ? & -> & ->) |
    [(? & ? & ? & ? & ? & ? & ? & -> & ->) | (? & ? & ? & ? & ? & ? & ? & -> & ->)]]; reflexivity)
    ltac:(rewrite E; intros ? ? ? H; discriminate H) ltac:(rewrite E; intros ? H; discriminate H))
    as (b & k & live & out & Hinf & Hr & Hsc & Hpt & Hb & Hnth & Hc).
  pose proof (R.address_space _ _ Hrdy) as Hfit.
  rewrite E in Hst, Hnth, Hc.
  destruct Ho as [(lo & hi & r & al & a1 & a2 & -> & ->) |
    [(lo & hi & r & al & a1 & a2 & a3 & -> & ->) | (bd & lo & hi & r & al & a1 & a2 & -> & ->)]].
  - destruct a1 as [n | |]; try (unfold checked_inst_rest in Hc; cbn beta iota zeta in Hc; discriminate Hc).
    exact (renew_not_unchecked ge md _ _ l (Z.of_nat k) Hmd Hinf Hr Hsc Hpt
      b k q lo hi r al n a2 rest live out why Hfit Hb Hnth eq_refl Hc Hst).
  - destruct a1 as [nl | |], a2 as [nh | |];
      try (unfold checked_inst_rest, hull_renewable in Hc; cbn beta iota zeta in Hc; discriminate Hc).
    exact (hull_renew_not_unchecked ge md _ _ l (Z.of_nat k) Hmd Hinf Hr Hsc Hpt
      b k q lo hi r al nl nh a3 rest live out why Hfit Hb Hnth eq_refl Hc Hst).
  - destruct a1 as [n | |]; try (unfold checked_inst_rest in Hc; cbn beta iota zeta in Hc; discriminate Hc).
    exact (half_not_unchecked ge md _ _ l (Z.of_nat k) Hmd Hinf Hr Hsc Hpt
      b k q bd lo hi r al n a2 rest live out why Hfit (R.freed_bounds _ _ Hrdy) Hb Hnth eq_refl Hc Hst).
Qed.

(** A conditional guard uses the value computed at its single definition. *)
Local Lemma guard_checked why : guard_form i ->
  inst_step ge (c_frame c) (c_mem c) i <> Some (IStop (Unchecked why)).
Proof.
  intros Hi Hst. destruct (guard_shape _ _ _ _ _ Hi Hst) as (q & o & a1 & a2 & E & Ho).
  destruct (accepted ltac:(rewrite E; destruct Ho as [(? & ? & ? & ? & ->) | (? & ? & ? & ? & ->)]; reflexivity)
    ltac:(rewrite E; intros ? ? ? H; discriminate H) ltac:(rewrite E; intros ? H; discriminate H))
    as (b & k & live & out & Hinf & Hr & Hsc & Hpt & Hb & Hnth & Hc).
  rewrite E in Hst, Hnth, Hc.
  destruct Ho as [(lo & hi & r & al & ->) | (lo & hi & r & al & ->)].
  - exact (renew_if_not_unchecked ge md _ _ l (Z.of_nat k) Hmd Hinf Hr (scope_plain_of _ _ _ Hsc) Hpt
      b k q lo hi r al a1 a2 rest live out why Hb Hnth eq_refl Hc Hst).
  - exact (check_limit_not_unchecked ge md _ _ l (Z.of_nat k) Hmd Hinf Hr (scope_plain_of _ _ _ Hsc) Hpt
      b k q lo hi r al a1 a2 rest live out why Hb Hnth eq_refl Hc Hst).
Qed.
End Point.

(** From a ready entry, no core instruction reached along a labelled run
    of a checked module can report a missing justification. *)
Theorem valid_no_unchecked : forall f xs fr m fuel s0 w0 trace c s w why,
  checked_module md -> ge_module ge = md -> ge_free ge = R.free ->
  In (IFunc f) md -> call_frame f xs = Some fr -> R.ready s0 m ->
  M.run registry ge (M.Running (mkConfig fr [] m fuel, s0) w0) trace (M.Running (c,s) w) ->
  Semantics.step ge c <> Done (Unchecked why).
Proof.
  intros f xs fr m fuel s0 w0 trace c s w why Hmd Hge Hfree Hin Hcf H0 Hrun E.
  pose proof (M.P.start_inv ge md f xs fr m fuel s0 Hmd Hin Hcf) as Hi0.
  pose proof (M.S.start_sinv ge md f xs fr m fuel Hmd Hin Hcf) as Hs0.
  destruct (M.run_preserve world _ _ _ _ _ _ Hge Hmd Hfree Hrun H0 Hi0 Hs0) as (Hr & _ & Hi & Hs).
  destruct (fr_doomed (c_frame c)) as [reason|] eqn:Ed.
  - pose proof (run_pending _ _ _ Hmd Hge Hfree Hrun H0 Hi0 Hs0
      ltac:(intros Hbad; exfalso; apply Hbad; exact (proj1 (proj2 (call_frame_entry f (xs,xs) fr Hcf))))) as Hp.
    assert (Hdm : fr_doomed (c_frame c) <> None) by congruence.
    exact (doomed_step_checked ge md c why Hmd Hdm (proj1 (proj1 Hs)) (Hp Hdm) E).
  - destruct (step_unchecked_inst _ _ _ Ed E) as (l & i & rest & j & Ha & Hstop).
    pose proof (proj1 (proj1 Hs)) as Hsh. simpl in Hsh. unfold shaped in Hsh. cbv zeta in Hsh.
    destruct Hsh as [Hinf Hsh]. rewrite Ha in Hsh. destruct Hsh as (_ & b & k & Hb & _ & Hk & _).
    assert (Hii : In i (b_insts b)).
    { rewrite <- (firstn_skipn k (b_insts b)). apply in_or_app. right. rewrite <- Hk. left. reflexivity. }
    pose proof (raw_tmp _ _ _ _ Hmd Hinf (proj1 (find_block_in _ _ _ Hb)) Hii) as Hraw.
    pose proof (access_checked c s Hmd Hr Hi Hs Ed l i rest j Ha why Hfree) as Hacc.
    pose proof (reuse_checked c s Hmd Hr Hi Hs Ed l i rest j Ha why) as Hreuse.
    pose proof (guard_checked c s Hmd Hi Hs Ed l i rest j Ha why) as Hguard.
    destruct (inst_unchecked_source _ _ _ _ _ Hstop)
      as [(q & kc & o & args & -> & Ho) | [(wd & off & v & a & ->) | [(off & v & a & es & ->) |
          [(r & cl & args & ->) | (r & g & args & x & m' & -> & _ & Hf)]]]].
    + destruct o; try discriminate Ho.
      all: solve [apply Hacc; [left; apply Hraw; eauto 10 | exact Hstop]
                 | apply Hreuse; [unfold reuse_form; eauto 12 | exact Hstop]
                 | apply Hguard; [unfold guard_form; eauto 10 | exact Hstop]].
    + exact (Hacc (or_introl (Hraw ltac:(right; right; left; do 4 eexists; reflexivity))) Hstop).
    + exact (Hacc (or_introl (Hraw ltac:(right; right; right; left; do 4 eexists; reflexivity))) Hstop).
    + exact (Hacc (or_intror (ex_intro _ r (ex_intro _ cl (ex_intro _ args eq_refl)))) Hstop).
    + rewrite Hfree in Hf. exact (R.free_checked _ _ _ _ Hf).
Qed.

(** ## Modules without checked instructions

    The [[validator]] also accepts modules before the compiler introduces
    checks. Such modules have no raw accesses or early checks. We track
    the remaining instructions in each frame to show that an outside
    return cannot introduce either kind of instruction. *)

Local Definition plain_frame (fr : frame) :=
  In (IFunc (fr_fn fr)) md /\ fr_doomed fr = None /\
  match fr_at fr with
  | Exec _ code _ => Forall (fun i => checked_inst i = false) code
  | _ => True
  end.

Local Definition plain (c : config) :=
  plain_frame (c_frame c) /\ Forall (fun cp => plain_frame (fst cp)) (c_callers c).

(** A fresh frame starts before its first block, with no pending trap. *)
Local Lemma plain_entry f xs fr : In (IFunc f) md -> packet_frame f xs = Some fr -> plain_frame fr.
Proof.
  intros Hin Hcf. destruct (call_frame_entry _ _ _ Hcf) as (Ef & Ed & l & _ & Ha).
  unfold plain_frame. rewrite Ef, Ed. destruct Ha as [-> | (ys & ->)]; auto.
Qed.

(** The module flag scans every instruction, including those in blocks
    that no execution visits. *)
Local Lemma plain_block f b : module_checked md = false -> In (IFunc f) md -> In b (fn_blocks f) ->
  Forall (fun i => checked_inst i = false) (b_insts b).
Proof.
  intros Hmc Hin Hb. apply Forall_forall. intros i Hi.
  destruct (checked_inst i) eqn:E; [|reflexivity].
  exfalso. apply Bool.diff_true_false. rewrite <- Hmc. symmetry. unfold module_checked.
  apply existsb_exists. exists (IFunc f). split; [exact Hin|]. simpl.
  apply existsb_exists. exists b. split; [exact Hb|]. apply orb_true_iff. left.
  apply existsb_exists. exists i. auto.
Qed.

(** Only an early check can set the doomed flag in an undoomed frame. *)
Local Lemma plain_result fr m i out od : fr_doomed fr = None -> checked_inst i = false ->
  doomed_result ge fr m i out = Some od -> od = (out, None).
Proof.
  intros Hd Hi H. assert (Ea : ahead_inst i = false).
  { destruct i; try reflexivity. destruct o; simpl in Hi; try discriminate; destruct k; reflexivity. }
  rewrite (doomed_result_other _ _ _ _ _ Ea), Hd in H.
  destruct out as [|o| | |]; try destruct o; congruence.
Qed.

(** A core step either consumes an instruction, enters a block, changes
    the call stack or pauses for the collector. Only block entry needs
    to inspect the module flag again. *)
Local Lemma plain_core ms ms' : ge_module ge = md -> module_checked md = false ->
  M.P.I.RM.mstep ge ms ms' -> plain (fst ms) -> plain (fst ms').
Proof.
  intros Hge Hmc H. destruct H as [c c' s Hstep | c q k s base s' Hstep Hsize Halloc | ];
    simpl; intros [[Hin [Hd Hat]] Hcs].
  - destruct (fr_at (c_frame c)) as [xs l | l from | l [|i rest] j] eqn:Ha.
    + destruct (step_snapshot _ _ _ _ _ Ha Hstep) as (Ec & Ef & _ & Ed & Ea).
      unfold plain, plain_frame. rewrite Ec, Ef, Ed, Ea. auto.
    + destruct (step_enter _ _ _ _ _ Ha Hstep) as (b & e & Hb & _ & ->).
      repeat split; simpl; auto. exact (plain_block _ _ Hmc Hin (proj1 (find_block_in _ _ _ Hb))).
    + unfold Semantics.step in Hstep. rewrite Ha in Hstep.
      destruct (M.P.I.jump_step_next _ _ _ _ _ Hstep) as [(t & _ & ->) | (_ & o & Hr)].
      * repeat split; auto.
      * destruct (return_step_next _ _ _ Hr) as (caller & pd & callers & e & m & Ec & ->).
        rewrite Ec in Hcs. inversion Hcs; subst. split; assumption.
    + inversion Hat as [|? ? Hi Hrest]; subst.
      destruct (step_exec_cons _ _ _ _ _ _ _ Ha Hstep ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & Ei & Er & En).
      rewrite (plain_result _ _ _ _ _ Hd Hi Er) in En. simpl in En.
      destruct (inst_next_next _ _ _ _ _ _ _ En) as [(e & locals & m & _ & ->) |
        (g & xs & pd & callee & E & Hcf & ->)].
      * repeat split; auto.
      * subst out. split.
        -- eapply plain_entry; [|exact Hcf]. rewrite <- Hge. exact (proj1 (inst_step_call_shape _ _ _ _ _ _ _ Ei)).
        -- constructor; [repeat split; auto | exact Hcs].
  - destruct (fr_at (c_frame c)) as [xs l | l from | l [|i rest] j] eqn:Ha.
    + destruct (step_snapshot_fresh _ _ _ _ _ _ Ha Hstep base) as (Ec & Ef & _ & Ed & Ea).
      unfold plain, plain_frame. rewrite Ec, Ef, Ed, Ea. auto.
    + exfalso. exact (step_enter_fresh _ _ _ _ _ _ Ha Hstep).
    + exfalso. unfold Semantics.step in Hstep. rewrite Ha in Hstep. exact (jump_step_not_fresh _ _ _ _ _ _ Hstep).
    + inversion Hat as [|? ? Hi Hrest]; subst.
      destruct (step_exec_cons _ _ _ _ _ _ _ Ha Hstep ltac:(discriminate) ltac:(discriminate))
        as (_ & out & od & Ei & Er & En).
      rewrite (plain_result _ _ _ _ _ Hd Hi Er) in En. simpl in En.
      destruct (inst_next_fresh _ _ _ _ _ _ _ _ En) as (k0 & _ & Ek).
      rewrite Ek. destruct (k0 base) as [[e locals] m]. repeat split; auto.
  - repeat split; auto.
Qed.

(** A returning outside call drops the call instruction and keeps the
    rest of the caller's block. A stopped machine needs no further proof. *)
Local Definition plain_state (st : M.state world) :=
  match st with M.Running ms _ => plain (fst ms) | M.Stopped _ _ _ => True end.

Local Lemma run_plain st trace last : ge_module ge = md -> module_checked md = false ->
  M.run registry ge st trace last -> plain_state st -> plain_state last.
Proof.
  intros Hge Hmc H. induction H; intros Hp; [exact Hp|]. apply IHrun.
  destruct H; try exact I.
  - exact (plain_core _ _ Hge Hmc H Hp).
  - destruct Hp as [[Hin [_ Hat]] Hcs]. destruct H as [_ [Ha _]].
    simpl in Hat. rewrite Ha in Hat. inversion Hat; subst. repeat split; auto.
Qed.

(** This form takes the validator's answer directly. In a plain module
    only the runtime's deallocator could still report an unchecked error,
    and its interface rules that out. *)
Corollary valid_module_no_unchecked : forall f xs fr m fuel s0 w0 trace c s w why,
  Validate.valid md = Some true -> ge_module ge = md -> ge_free ge = R.free ->
  In (IFunc f) md -> call_frame f xs = Some fr -> R.ready s0 m ->
  M.run registry ge (M.Running (mkConfig fr [] m fuel, s0) w0) trace (M.Running (c,s) w) ->
  Semantics.step ge c <> Done (Unchecked why).
Proof.
  intros f xs fr m fuel s0 w0 trace c s w why Hv Hge Hfree Hin Hcf H0 Hrun.
  destruct (module_checked md) eqn:Hmc.
  - exact (valid_no_unchecked _ _ _ _ _ _ _ _ _ _ _ _ (conj Hv Hmc) Hge Hfree Hin Hcf H0 Hrun).
  - destruct (run_plain _ _ _ Hge Hmc Hrun (conj (plain_entry f (xs,xs) fr Hin Hcf) (Forall_nil _)))
      as [[_ [Hd Hat]] _]. intros E.
    destruct (step_unchecked_inst _ _ _ Hd E) as (l & i & rest & j & Ha & Hstop).
    rewrite Ha in Hat. inversion Hat as [|? ? Hi _]; subst.
    destruct (inst_unchecked_source _ _ _ _ _ Hstop)
      as [(q & kc & o & args & -> & Ho) | [(wd & off & v & a & ->) | [(off & v & a & es & ->) |
          [(r & cl & args & ->) | (r & g & args & x & m' & -> & _ & Hf)]]]]; try discriminate Hi.
    + destruct o; discriminate.
    + rewrite Hfree in Hf. exact (R.free_checked _ _ _ _ Hf).
Qed.

(** The labelled machine can still stop with [ContractViolation]. Only
    a core step could produce [Unchecked], and the validator excludes it. *)
Corollary no_unchecked_end : forall f xs fr m fuel s0 w0 trace c s w suffix ms' w' why,
  Validate.valid md = Some true -> ge_module ge = md -> ge_free ge = R.free ->
  In (IFunc f) md -> call_frame f xs = Some fr -> R.ready s0 m ->
  M.run registry ge (M.Running (mkConfig fr [] m fuel, s0) w0) trace (M.Running (c,s) w) ->
  ~ M.step registry ge (M.Running (c,s) w) suffix (M.Stopped (CoreEnd (Unchecked why)) ms' w').
Proof.
  intros f xs fr m fuel s0 w0 trace c s w suffix ms' w' why Hv Hge Hfree Hin Hcf H0 Hrun Hstep.
  exact (valid_module_no_unchecked _ _ _ _ _ _ _ _ _ _ _ _ Hv Hge Hfree Hin Hcf H0 Hrun
    (M.unchecked_is_core world _ _ _ _ _ _ _ _ _ Hstep)).
Qed.
End Runs.
End ExternalSound.
