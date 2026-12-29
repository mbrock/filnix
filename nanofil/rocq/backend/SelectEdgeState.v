(** A jump reads all its [[phi]] inputs before it writes any result.
    The processor then checks the thread flags if the jump requests
    a [[poll]]. We track the new pointer slots across the moves so
    that the collector sees the results rather than the inputs. *)

From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Dominance Walk.
From Backend Require Import Asm Plan Layout Regs Amd64Machine Amd64StaticUsesLines Amd64File Amd64AuditCompiler
  Located LocatedAllocation LocatedCuts Gimso SelectRep SelectCopy SelectJump SelectFragment SelectDriver
  SelectInv SelectRetained SelectRuntime SelectFlow SelectLiveness SelectPhiBindings SelectRuntimePoll
  SelectSpill SelectPhiLiteral SelectMemoryALU SelectFlightInputs SelectWindows.
Import ListNotations.
Local Open Scope Z_scope.

(** The located machine writes all the results in one step. A slow
    poll can overwrite its scratch registers only after those writes. *)
Lemma enter_written md ge f st locals cs p dst m fuel target last out e :
  let lo := layout_of md in let pm := lo_place lo f in let ps := b_phis target in
  fuel < 0 -> find_block dst (fn_blocks f) = Some target ->
  phis_env ge ps (Some p) (view pm st) = Some e -> writes pm (map Single.phi_name ps) (view pm st) e st last ->
  loses (if polls_into f p dst then lo_poll lo f else nothing) last out ->
  lstep ge lo (enter_at f st locals cs p (To dst) m fuel)
    (at_inst f out locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
Proof.
  intros lo pm ps Neg Found Phis Writes Lost.
  eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
    (c':=mkConfig (Semantics.mkFrame f e locals None (Exec dst (b_insts target) (b_jump target))) (callers_of lo cs) m (fuel-1));
    try apply loses_same; try reflexivity.
  - apply step_next. cbn -[find_block view phis_env lo_place]. rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found.
    cbn -[view phis_env lo_place]. unfold pm,ps in Phis. now rewrite Phis.
  - cbn -[find_block view]. rewrite Found. exact Writes.
  - exact Lost.
Qed.

(** The collector must still find a pointer after the jump. We check
    where the processor put each new pointer and show that it left
    the other pointers the block needs intact. *)
Lemma edge_state w md os rt (a : addresses rt (output_lines os)) ge c s f st locals cs p dst m fuel target last u v point :
  let lo := layout_of md in let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let entry := enter_at f st locals cs p (To dst) m fuel in
  let next := at_inst f last locals cs dst (b_insts target) (b_jump target) m (fuel-1) in
  program_ok md ge -> SelectRuntime.ready w md c -> In (IFunc f) md -> find_block dst (fn_blocks f) = Some target ->
  (forall b, point <> Enter b None) -> reached md ge c curr -> local_path ge lo [] curr entry -> lstep ge lo entry next ->
  active_frame w md os a c s curr u -> resident w md c curr u -> SelectRep.active md s next v ->
  private_effect s curr u next v -> slot_flow lo s curr u last v (pointers (b_phis target)) ->
  active_frame w md os a c s next v /\ resident w md c next v.
Proof.
  intros lo curr entry next (Valid & Plain & Reads & Env) Ready Fn Found Point Path Jump Step State Roots New Effect Flow.
  assert (Steps : local_path ge lo (pointers (b_phis target)) curr next).
  { eapply rt_trans with (y:=entry).
    - clear -Jump. induction Jump as [i j [One [CS Def]]|i|i j k _ A _ B].
      + apply rt_step. split; [exact One|]. split; [exact CS|]. intros n T D off L. now destruct (Def n T D off L).
      + apply rt_refl.
      + eapply rt_trans; eassumption.
    - apply rt_step. split; [exact Step|]. split; [reflexivity|].
      intros n T Def off Low. cbn [entry enter_at lc_frame lf_fn lf_at point_defs edge_label] in Def.
      rewrite Found in Def. apply in_map_iff in Def as ([d k pairs] & Eq & Member). cbn in Eq. subst d.
      assert (Class : In (n,k) (function_temps f)).
      { apply in_or_app. right. apply in_flat_map. exists target. split; [exact (proj1 (find_block_in _ _ _ Found))|].
        apply in_or_app. left. apply in_map_iff. exists (Phi n k pairs). now split. }
      rewrite (unique_class _ _ _ _ (valid_function_temps _ _ Valid Fn) Class T) in Member.
      apply in_flat_map. exists (Phi n P pairs). split; [exact Member|now left]. }
  split; [eapply keep_frame; eassumption|].
  eapply private_roots; [exact Ready|exact State|exact New|exact Roots|exact Effect|exact Point|discriminate|].
  intros K ro Meta Old. eapply local_demands with (u:=u); [exact Valid|exact Plain|exact Reads|exact Env|
    exact Ready|exact Path|exact Steps|exact Flow|exact (here _ _ _ _ _ _ _ _ State)|exact New|exact Meta|reflexivity|exact Old].
Qed.

(** A constant pointer has no authority over memory. The check
    requires a separate write of zero to its [[lower]] slot. *)
Definition literal_edge pm p ps lines :=
  let ops := flat_map (assignments pm p) ps in
  forallb (constants pm p) ps && separate (map fst ops) &&
    (if same_lines lines (flat_map literal_lines ops) then true else false).

(** The trace ends before the processor tests the thread flags or
    jumps to the target. The located step can therefore account for
    either the fast path or the register losses on the slow path. *)
Lemma edge_trace w md os rt (a : addresses rt (output_lines os)) ge c s x st locals cs p dst m fuel target u point lines :
  let lo := layout_of md in let f := fn x in let pm := allocated_placement f (lowered x) (context x) in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  let entry := enter_at f st locals cs p (To dst) m fuel in
  let exec := fun t => at_inst f t locals cs dst (b_insts target) (b_jump target) m (fuel-1) in
  program_ok md ge -> SelectRuntime.ready w md c -> In x (items md) -> find_block dst (fn_blocks f) = Some target ->
  fuel < 0 -> (forall b, point <> Enter b None) -> reached md ge c curr -> local_path ge lo [] curr entry ->
  active_frame w md os a c s curr u -> resident w md c curr u -> backed c u ->
  literal_edge pm p (b_phis target) lines = true ->
  exists post, trace a c lo curr lines u post /\ forall v, post v -> exists last,
    backed c v /\ active_frame w md os a c s (exec last) v /\ resident w md c (exec last) v /\
    forall out, loses (if polls_into f p dst then lo_poll lo f else nothing) last out -> lstep ge lo entry (exec out).
Proof.
  intros lo f pm curr entry exec Program Ready X Found Neg Point Path Jump State Roots Map Check.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. fold f in Plan,Ctx,At.
  assert (Place : lo_place lo f = pm).
  { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Decl : NoDup (map fst (pm_temps pm))) by (apply (valid_function_temps md _ (proj1 Program) At)).
  assert (Rep : body pm (context x) s st u).
  { destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P0 & C0 & Body). cbn [curr lc_frame lf_fn lf_store] in P0,C0,Body.
    rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-. now rewrite <- Place. }
  assert (Free : frame_slots pm (context x) s u).
  { intros d k off T H. exact (slots _ _ _ _ _ _ _ _ State _ _ d k off Plan Ctx T H). }
  set (ps := b_phis target) in *.
  assert (Moves : exists post, trace a c lo curr lines u post /\ forall v, post v -> exists last e,
    body pm (context x) s last v /\ Amd64Machine.mapped v = Amd64Machine.mapped u /\ local_bytes s u v /\ inherits st last /\
    slot_flow lo s curr u last v (pointers ps) /\ phis_env ge ps (Some p) (view pm st) = Some e /\
    writes pm (map Single.phi_name ps) (view pm st) e st last).
  { unfold literal_edge in Check. cbn zeta in Check. rewrite !andb_true_iff in Check. destruct Check as [[All Sep] Eq].
    destruct (same_lines _ _) as [Code|]; [subst lines|discriminate].
    eexists. split; [exact (literals a c lo curr pm (context x) s (bounds_at _ _ _ _ _ _ _ _ State) _ st u Rep
      (proj1 (separate_ok _ Sep)) (literal_homes _ _ _ All _ _ _ _ _ _ Ctx eq_refl Free Sep))|].
    intros v (last & Frame & Mapped & Private & Done).
    destruct (constant_flow _ _ _ All lo s curr st last u v Place Done) as [Keep Flow].
    destruct (constant_writes _ _ _ All ge s st last u v Decl Done) as (e & Phis & Writes).
    exists last,e. repeat first [assumption | split]. }
  destruct Moves as (post & Trace & End). exists post. split; [exact Trace|]. intros v Done.
  destruct (End v Done) as (last & e & Frame & Mapped & Private & Keep & Flow & Phis & Writes).
  exists last. split; [unfold backed; now rewrite Mapped|].
  rewrite <- Place in Phis,Writes,Frame.
  pose proof (enter_written md ge f st locals cs p dst m fuel target last last e Neg Found Phis Writes (loses_same _ _)) as Step.
  assert (New : SelectRep.active md s (exec last) v) by (exists (lowered x),(context x); exact (conj Plan (conj Ctx Frame))).
  assert (Eff : private_effect s curr u (exec last) v).
  { split; [reflexivity|]. split; [reflexivity|]. exact (conj Keep (conj Mapped (conj eq_refl Private))). }
  destruct (edge_state w md os rt a ge c s f st locals cs p dst m fuel target last u v point Program Ready At Found Point Path Jump Step State Roots New Eff Flow) as [After Live].
  split; [exact After|]. split; [exact Live|]. intros out Lost. eapply enter_written; eassumption.
Qed.
