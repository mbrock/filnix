(** A caller can receive a function pointer without knowing the function's name.
    We identify this service by the registered [[lower]] in its [[capability]].
    Both machines record the same call, arguments, result and new memory. *)
From Stdlib Require Import List ZArith Lia Bool.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate Machine
  Dominance Walk Steps Invariant Single ExternalCalls ExternalMachine.
From Backend Require Import Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts
  LocatedCoverage LocatedSlots LocatedSharedCaps SelectTerms OpenIR OpenLocated.
From Backend Require LinkedIR LocatedMemory.
Import ListNotations.
Local Open Scope Z_scope.

Record event := ReturnAt {
  base : Z; operand : name; label : name; dest : call_result; args : list arg;
  rest : list inst; branch : jump; actual : list word; answer : outcome; after : Memory.mem
}.
Definition code x := RawCall (dest x) (Tmp (operand x)) (args x).
Definition source x := Exec (label x) (code x :: rest x) (branch x).
Definition target x := Exec (label x) (rest x) (branch x).
Definition pointer b := mkPtr b (OpaqueFn b).

Lemma check_exact ge a b : function_check_res ge (mkPtr a (OpaqueFn b)) = Some ok <->
  a = b /\ In b (ge_opaque ge).
Proof.
  unfold function_check_res. cbn [ptr_addr ptr_cap].
  destruct ((b =? a) && existsb (Z.eqb b) (ge_opaque ge))%bool eqn:H.
  - rewrite andb_true_iff, Z.eqb_eq, existsb_exists in H.
    destruct H as [-> [z [Member Eq]]]. apply Z.eqb_eq in Eq. subst z. tauto.
  - split; [discriminate|]. intros [-> Member]. rewrite Z.eqb_refl in H.
    assert (existsb (Z.eqb b) (ge_opaque ge) = true)
      by (apply existsb_exists; exists b; now rewrite Z.eqb_refl).
    rewrite H0 in H. discriminate.
Qed.

Definition at_lower ge c x := let fr := c_frame c in
  fr_doomed fr = None /\ fr_at fr = source x /\
  value_x ge (fr_env fr) F (Tmp (operand x)) = Some (WPtr (pointer (base x))) /\
  function_check_res ge (pointer (base x)) = Some ok.

Lemma not_named ge c x : at_lower ge c x -> forall s, ~ open_site ge c s.
Proof.
  intros (_ & At & Value & _) s [(_ & Direct & _)|(_ & q & b & Raw & Named & _)].
  - rewrite At in Direct. discriminate.
  - rewrite At in Raw. unfold source,code in Raw. injection Raw as _ _ <- _ _ _.
    rewrite Value in Named. discriminate.
Qed.

(** A different effect alone cannot resume this caller. The core machine stops
    at the raw call, and neither of the existing import rules applies. *)
Lemma no_old_step ge c x : at_lower ge c x -> forall E d, ~ open_step E ge c d.
Proof.
  intros Site E d Move. inversion Move as [a z Core|a s xs o m e Named]; subst.
  - assert (StuckHere : match Semantics.step ge c with Stuck _ => True | _ => False end).
    { destruct Site as (Live & At & Value & Check).
      unfold Semantics.step. rewrite At, Live. unfold source,code,inst_step. rewrite Value.
      destruct (map_option (arg_x ge (fr_env (c_frame c))) (args x)); [rewrite Check|]; exact I. }
    destruct Core as [c d Eq|c q k b Eq Fresh]; rewrite Eq in StuckHere; exact StuckHere.
  - exact (not_named _ _ _ Site s Named).
Qed.

(** The memory contract uses only the result binding. We require it for every
    site with that binding, without choosing a symbol for the service. *)
Definition bound extra ge d xs m o t := forall s, site_result s = d -> E_roots extra ge s xs m o t.
Lemma same_bound extra ge s xs m o t : bound extra ge (site_result s) xs m o t <->
  E_roots extra ge s xs m o t.
Proof.
  split; [intro B; exact (B s eq_refl)|]. intros B s' Eq.
  unfold E_roots in *. now rewrite Eq.
Qed.

Definition service := genv -> Z -> call_result -> list arg -> list word ->
  Memory.mem -> outcome -> Memory.mem -> Prop.
Definition returns extra (S : service) ge c x e :=
  at_lower ge c x /\
  map_option (arg_x ge (fr_env (c_frame c))) (args x) = Some (actual x) /\
  S ge (base x) (dest x) (args x) (actual x) (c_mem c) (answer x) (after x) /\
  bound extra ge (dest x) (actual x) (c_mem c) (answer x) (after x) /\
  returned_env (dest x) (answer x) (fr_env (c_frame c)) = Some e.
Definition resume_ir c x e := let fr := c_frame c in
  mkConfig (mkFrame (fr_fn fr) e (fr_locals fr) None (target x)) (c_callers c) (after x) (c_fuel c).

(** The old rules handle all steps without an opaque return. A service cannot
    supply a new destination, continuation, or list of argument expressions. *)
Definition step extra E S ge ev c d := match ev with
  | None => open_step E ge c d
  | Some x => exists e, returns extra S ge c x e /\ d = resume_ir c x e
  end.
Definition lstep_with extra E S ge lo ev l next := match ev with
  | None => open_lstep E ge lo l next
  | Some x => let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
    exists s0 s1 s2 v,
    let c := config_of lo (mkLConfig (with_store lf s0) (lc_callers l) (lc_mem l) (lc_fuel l)) in
    loses (lost_before lo (lf_fn lf) (lf_at lf)) (lf_store lf) s0 /\
    returns extra S ge c x v /\
    loses (lost_during lo (lf_fn lf) (lf_at lf)) s0 s1 /\
    writes pm (result_names (dest x)) (fr_env (c_frame c)) v s1 s2 /\
    next = mkLConfig (placed (c_frame (resume_ir c x v)) s2) (lc_callers l) (after x) (lc_fuel l)
  end.

Definition disabled : service := fun _ _ _ _ _ _ _ _ => False.
Lemma old_step extra E ge c d : (exists ev, step extra E disabled ge ev c d) <-> open_step E ge c d.
Proof.
  split; [intros [[x|] H]; [destruct H as (e & (_ & _ & Bad & _) & _); contradiction|exact H]|now exists None].
Qed.
Lemma old_lstep extra E ge lo l next :
  (exists ev, lstep_with extra E disabled ge lo ev l next) <-> open_lstep E ge lo l next.
Proof.
  split; [intros [[x|] H]; [|exact H]|now exists None].
  destruct H as (a & b & u & v & _ & (_ & _ & Bad & _) & _). contradiction.
Qed.

Lemma keep_history md ge c x e : valid md = Some true -> tracked md c ->
  at_lower ge c x -> returned_env (dest x) (answer x) (fr_env (c_frame c)) = Some e ->
  tracked md (resume_ir c x e).
Proof.
  intros V (Stack & M & D & R & Old) (_ & At & _) Bind. rewrite At in R.
  split; [exact Stack|]. split; [exact M|]. eexists. split.
  - eapply (route_ready _ _ _ _ _ _ V M R (instr _ _ _ _ _)).
  - eapply (history_inst _ _ ge _ (c_mem c) _ _ Old).
    + inversion R as [| |b k ins B Reach K Bound Scope]; subst.
      exists b. split; [exact (proj1 (find_block_in _ _ _ B))|].
      exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K))).
    + unfold code. rewrite raw_call_defs. intros n N. exact (returned_env_other _ _ _ _ _ Bind N).
    + discriminate.
Qed.

(** The allocator protects both the function operand and each argument across
    the early register losses. The returned values go to the same result names
    in both runs, and both runs can continue with the same history invariant. *)
Theorem simulate_cut extra E S ge ev c l next : let md := ge_module ge in let lo := OpenLocated.layout_of md in
  valid md = Some true -> plain_module md -> no_dropped_reads md -> tracked md c ->
  invariant needed lo md c l -> lstep_with extra E S ge lo ev l next ->
  exists d, step extra E S ge ev c d /\ tracked md d /\ invariant needed lo md d next /\ snapshot_agrees lo d next.
Proof.
  intros md lo V Plain Reads Track Inv Move. destruct ev as [x|].
  2: { destruct (OpenLocated.simulate_cut _ _ _ _ _ V Plain Reads Track Inv Move) as (d & IR & Cut).
       exists d. split; [exact IR|]. split; [exact (open_track _ _ _ _ _ V Plain eq_refl IR Track)|exact Cut]. }
  pose proof (OpenLocated.needed_layout md V Plain Reads) as Layout.
  destruct Inv as [f e st ls why pt cs ds m fuel D M Stack R Cov A].
  destruct Move as (s0 & s1 & s2 & v & Early & ((Doom & At & Value & Check) & Args & Call & Limit & Bind) & Loss & Write & ->).
  cbn [config_of frame_of with_store lc_frame lc_mem lf_fn lf_store lf_at lf_doomed c_frame fr_doomed fr_at fr_env c_mem] in *.
  apply (before _ _ _ _ _ _ _ _ _ Layout M R Early) in A. subst why pt.
  set (old := mkConfig (mkFrame f e ls None (source x)) cs m fuel).
  assert (Read : agree (fun n => In n (next_uses (source x))) e (view (lo_place lo f) s0)).
  { intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)]. }
  assert (Site : at_lower ge old x).
  { split; [reflexivity|]. split; [reflexivity|]. split; [|exact Check]. cbn [old c_frame fr_env].
    rewrite (values ge e _ (Tmp (operand x) :: map arg_value (args x)) Read (Tmp (operand x)) (or_introl eq_refl) F).
    exact Value. }
  pose proof (results (dest x) (answer x) _ _ _ A) as Both. fold lo in Both. rewrite Bind in Both.
  destruct (returned_env _ _ e) as [e'|] eqn:Return in Both; [|contradiction].
  pose proof (keep_history _ _ _ _ _ V Track Site Return) as Hist.
  exists (resume_ir old x e'). split.
  { exists e'. split; [|reflexivity]. split; [exact Site|]. split.
    - cbn [old c_frame fr_env]. rewrite (arguments ge e _ (Tmp (operand x)) (args x) Read). exact Args.
    - exact (conj Call (conj Limit Return)). }
  split; [exact Hist|]. split; [|intros lab Bad; discriminate].
  pose proof (instr f (label x) (code x) (rest x) (branch x)) as Path.
  pose proof (route_ready _ _ _ _ _ _ V M R Path) as Next.
  assert (C : LocatedLive.covered f (extend D (map fst (inst_temp_defs (code x))))).
  { intros n [N|N]; auto. apply in_map_iff in N as (p & <- & P).
    inversion R as [| |b k ins B Reach K Bound Scope]; subst.
    apply in_map. unfold function_temps. apply in_or_app. right. apply in_flat_map.
    exists b. split; [exact (proj1 (find_block_in _ _ _ B))|]. apply in_or_app. right.
    apply in_flat_map. exists (code x). split; [exact (nth_error_In _ _ (proj1 (skipn_cons _ _ _ _ _ K)))|exact P]. }
  eapply linked; [exact M|exact Stack|exact Next|exact C|].
  eapply (tracked_write _ V Plain Reads _ _ _ _ _ _ _ v s0 s1 _ M R Path (proj2 Hist) C);
    unfold code; try rewrite raw_call_defs.
  - exact Both.
  - intros n N. exact (returned_env_other _ _ _ _ _ Bind N).
  - exact Loss.
  - exact Write.
Qed.
