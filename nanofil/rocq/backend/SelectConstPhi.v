(** When two paths meet, a [[phi]] can choose a null pointer on one
    path and a different address on the other. Neither constant gives
    the program permission to read memory. We check that the processor
    writes zero to the [[lower]] slot as well as setting the address. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require IRNotation.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels Amd64AuditCompiler Amd64Survives
  Amd64StaticUsesLines Amd64Compiled Amd64File Located LocatedAllocation LocatedTyped LocatedCuts LocatedNeed
  Gimso SelectRep SelectFile SelectLayout SelectFragment SelectCopy SelectMoves SelectJump SelectDriver SelectInv
  SelectWindows SelectMemoryALU SelectFlightInputs SelectPhiLiteral SelectPhiBindings.
From Backend Require SelectPhi SelectFused SelectPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition constant_edge x p dst target :=
  let pm := allocated_placement (fn x) (lowered x) (context x) in
  let ps := b_phis target in let ops := flat_map (assignments pm p) ps in
  forallb (constants pm p) ps && separate (map fst ops) &&
    (if same_lines (redge_moves (context x) p (To dst) "j") (flat_map literal_lines ops) then true else false) &&
    match emitted x with [] => false | _ => SelectFused.no_calls x end.

Definition fam_const_phi x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto (To dst))) => match find_block dst (fn_blocks (fn x)) with
      | Some target => match b_phis target with [] => false | _ => constant_edge x (eb_label eb) dst target end
      | None => false end
    | _ => false end
  | _ => false end.

Lemma enter_constants md ge f st locals cs p dst m fuel target s last u v :
  let lo := layout_of md in let pm := lo_place lo f in let ps := b_phis target in
  fuel < 0 -> find_block dst (fn_blocks f) = Some target -> NoDup (map fst (pm_temps pm)) ->
  forallb (constants pm p) ps = true -> written s st last u v (flat_map (assignments pm p) ps) ->
  local_path ge lo (pointers ps) (enter_at f st locals cs p (To dst) m fuel)
    (at_inst f last locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
Proof.
  intros lo pm ps Neg Found Unique All Done.
  destruct (constant_writes pm p ps All ge s st last u v Unique Done) as (e & Phis & Writes).
  apply rt_step. split.
  - eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
      (c':=mkConfig (Semantics.mkFrame f e locals None (Exec dst (b_insts target) (b_jump target))) (callers_of lo cs) m (fuel-1));
      try apply loses_same; try reflexivity.
    + apply step_next. cbn -[find_block view phis_env lo_place]. rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found.
      cbn -[view phis_env lo_place]. match goal with |- context [phis_env ?g ?bs ?pred ?env] =>
        change (phis_env g bs pred env = Some e) in Phis end. now rewrite Phis.
    + cbn -[find_block view lo_place]. rewrite Found. exact Writes.
  - split; [reflexivity|]. intros n T Def off Low. cbn [enter_at lc_frame lf_fn lf_at point_defs edge_label] in Def.
    rewrite Found in Def. apply in_map_iff in Def as ([d k pairs] & Eq & Member). cbn in Eq. subst d.
    change (In (n,P) (function_temps f)) in T. rewrite <- (allocated_inventory (Abi.module_symbols md) f) in T.
    destruct (declared pm p ps All n k pairs Member) as (z & _ & _ & D & _).
    rewrite (unique_class _ _ _ _ Unique D T) in Member. apply in_flat_map. exists (Phi n P pairs). split; [exact Member|now left].
Qed.

Section Edge.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line))) {rt : linkage}
  (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

(** The dispatcher identifies the jump at the current cut. It also
    supplies the located step to the point where the block reads
    its incoming values. Neither fact depends on the move schedule. *)
Hypothesis jump_start : forall x c l pc u n eb j, action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump j) ->
  (match j with JGoto _ | JBranch _ _ _ => True | _ => False end) ->
  site os md x l pc -> inv w md os a ge c l pc u ->
  exists s0 st locals cs xs m fuel b gs, pc = start os x /\
    l = at_inst (fn x) st locals cs (eb_label eb) xs j m fuel /\
    fuel < 0 /\ (local_objects (fn x) = [] -> locals = []) /\
    active_frame w md os a c s0 l u /\ prepared_insts xs = [] /\
    nth_error (allocated_blocks (lowered x)) n = Some eb /\ aligned (lowered x) b eb gs /\
    placed_at (output_lines os) pc (emitted x).
Hypothesis goto_local : forall f st locals cs b xs t m fuel, prepared_insts xs = [] ->
  local_path ge lo [] (at_inst f st locals cs b xs (JGoto t) m fuel) (enter_at f st locals cs b t m fuel).

Theorem run_const_phi : validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  unique_labels (output_lines os) = true -> force_pieces (module_code_allocated md) = Some os ->
  run_family w md os a ge hs fam_const_phi.
Proof.
  intros Valid Plain Reads Env Unique Built x c l pc u Ok Site Cut Machine Inv. pose proof Site as (X & _ & Listed & _).
  unfold fam_const_phi in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[dst|]| | | | |] end; try discriminate.
  destruct (find_block _ _) as [target|] eqn:Found; [|discriminate].
  destruct (b_phis target) eqn:Ps; [discriminate|]. unfold constant_edge in Ok. cbn zeta in Ok.
  rewrite !andb_true_iff in Ok. destruct Ok as [[[All Sep] Eq] Lines].
  destruct (same_lines _ _) as [Code|]; [|discriminate].
  assert (Nonempty : emitted x <> []) by (destruct (emitted x);discriminate).
  assert (No : resumes os md x = []) by (apply SelectFused.no_returns; destruct (emitted x); [contradiction|exact Lines]).
  destruct (jump_start x c l pc u n eb (JGoto (To dst)) Act Jump I Site Inv)
    as (s0 & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Locals & CurrentFrame & Empty & E & Aligned & Here).
  pose proof (here _ _ _ _ _ _ _ _ CurrentFrame) as State. pose proof (bounds_at _ _ _ _ _ _ _ _ CurrentFrame) as Bounds.
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
  pose proof Inv as [Ready Outside Origin (z & init & first & Zneg & Start & Path) Map _ Roots Program].
  set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (To dst)) m fuel).
  set (entry := enter_at (fn x) st locals cs (eb_label eb) (To dst) m fuel).
  set (pm := allocated_placement (fn x) (lowered x) (context x)) in *.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _).
  assert (Place : lo_place lo (fn x) = pm).
  { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Decl : NoDup (map fst (pm_temps pm))) by (apply (valid_function_temps md _ Valid); now apply nth_error_In in At).
  assert (Rep : body pm (context x) s0 st u).
  { destruct State as (pl & rc & P0 & C0 & Body). cbn [curr at_inst lc_frame lf_fn lf_store] in P0,C0,Body.
    rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-. now rewrite <- Place. }
  assert (Free : frame_slots pm (context x) s0 u).
  { intros d k off T H. exact (slots _ _ _ _ _ _ _ _ CurrentFrame _ _ d k off Plan Ctx T H). }
  pose proof (literals a c lo curr pm (context x) s0 Bounds _ st u Rep (proj1 (separate_ok _ Sep))
    (literal_homes _ _ _ All _ _ _ _ _ _ Ctx eq_refl Free Sep)) as Run.
  rewrite <- Code in Run.
  refine (SelectPhi.edge_prefix os md Unique a ge hs Built x n eb b gs dst j c curr u _ _
    X Listed Act Jump E Aligned Here No Nonempty
    (SelectPair.run_trace a hs ge lo (cuts os md) _ c curr (start os x) u _ _ Run) Label _).
  - intros v (last & Frame & Mapped & Private & Done).
    set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
    assert (New : active md s0 out v).
    { exists (lowered x),(context x). split; [exact Plan|]. split; [exact Ctx|].
      change (body (lo_place lo (fn x)) (context x) s0 last v). now rewrite Place. }
    assert (Steps : local_path ge lo (pointers (b_phis target)) curr out).
    { eapply rt_trans with (y:=entry).
      - pose proof (goto_local (fn x) st locals cs (eb_label eb) xs (To dst) m fuel Empty) as Goto.
        fold curr entry in Goto. clear -Goto. induction Goto as [i j [Step [CS Def]]|i|i j k _ A _ B].
        + apply rt_step. split; [exact Step|]. split; [exact CS|]. intros n T D off L. now destruct (Def n T D off L).
        + apply rt_refl.
        + eapply rt_trans; eassumption.
      - rewrite <- Place in All,Done,Decl. eapply rt_trans; [exact (enter_constants md ge (fn x) st locals cs (eb_label eb)
          dst m fuel target s0 last u v Neg Found Decl All Done)|].
        rewrite Insts. now apply local_locations. }
    destruct (constant_flow _ _ _ All lo s0 curr st last u v Place Done) as [Keep Flow].
    assert (Eff : private_effect s0 curr u out v) by (split; [reflexivity|];split;[reflexivity|];exact (conj Keep (conj Mapped (conj eq_refl Private)))).
    exists out. split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply leaf. split; [now apply Next|]. constructor; try assumption.
    + exists z,init,first. split; [exact Zneg|]. split; [exact Start|]. eapply rt_trans; [exact Path|exact (local_run _ _ _ _ _ Steps)].
    + unfold backed. now rewrite Mapped.
    + apply running; [|exists s0; eapply keep_frame; [exact Ready|exact CurrentFrame|exact New|exact Eff]|exact StartItem].
      split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
    + eapply private_roots; [exact Ready|exact CurrentFrame|exact New|exact Roots|exact Eff|discriminate|discriminate|].
      intros K ro Meta Old. eapply local_demands with (u:=u); [exact Valid|exact Plain|exact Reads|exact Env|
        exact Ready|exact (path _ _ _ _ _ _ _ _ _ Inv)|exact Steps|exact Flow|exact State|exact New|exact Meta|reflexivity|exact Old].
Qed.
End Edge.

Module ConstantEdges.
Import IRNotation.

(** The flag selects either zero or an address too large for 32 bits.
    Both paths must clear the pointer's lower word before returning. *)
Definition diamond := [IFunc ir_fn{ "export" "choose"(W %"flag") -> (RClass P) {
  @"start": => br %"flag" ? "yes" : "no";
  @"yes": => goto "join";
  @"no": => goto "join";
  @"join" [%"x" : P = phi("yes" => #0, "no" => #4294967297)]: => ret %"x"
} }].

(** Eight live results cannot all fit in the seven registers. Each
    constant needs more than 32 bits, so the spill uses RAX. *)
Definition pressure := [IFunc ir_fn{ "export" "sum"() -> (RClass L) {
  @"start": => goto "join";
  @"join" [%"a" : L = phi("start" => #4294967297); %"b" : L = phi("start" => #4294967298);
           %"c" : L = phi("start" => #4294967299); %"d" : L = phi("start" => #4294967300);
           %"e" : L = phi("start" => #4294967301); %"f" : L = phi("start" => #4294967302);
           %"g" : L = phi("start" => #4294967303); %"h" : L = phi("start" => #4294967304)]:
    %"i" : L = Add %"a", %"b"; %"j" : L = Add %"i", %"c";
    %"k" : L = Add %"j", %"d"; %"l" : L = Add %"k", %"e";
    %"m" : L = Add %"l", %"f"; %"n" : L = Add %"m", %"g";
    %"r" : L = Add %"n", %"h" => ret %"r"
} }].

End ConstantEdges.

Example selected_constants : validated ConstantEdges.diamond /\ validated ConstantEdges.pressure /\
  match force_pieces (module_code_allocated ConstantEdges.diamond), force_pieces (module_code_allocated ConstantEdges.pressure) with
  | Some _,Some _ => List.length (filter fam_const_phi (items ConstantEdges.diamond)) = 2%nat /\
                     List.length (filter fam_const_phi (items ConstantEdges.pressure)) = 1%nat
  | _,_ => False end.
Proof. vm_compute. repeat split. Qed.
