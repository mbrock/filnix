(** A [[phi]] reads its inputs before any edge move runs. In a variadic
    body the public packet supplies the initial values, even when the
    active function is a nested callee. We follow those values along
    the public IR path to justify both shared homes and register moves. *)
From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Import Abi Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage
  LocatedSlots LocatedSharedCaps LocatedTyped Gimso SelectRep SelectInv SelectTyped SelectDriver
  Plan Layout RegsProof Amd64Word Amd64Machine Amd64AllocatedHome SelectGoto SelectHeap SelectMoves
  SelectCopy SelectJump Amd64Flow Amd64ProcedureLoop Amd64AuditCompiler Amd64Labels SelectWindows SelectLayout
  SelectEdges Amd64StaticUsesLines Amd64Survives Amd64Compiled Asm Emit Amd64File Amd64Procedure
  Amd64AuditDecode Amd64LoopGuard SelectFile SelectBranch Fuse SelectRouting.
From Backend Require Import SelectPhi LocatedBindings.
From Backend Require LocatedMemory SelectHomes PacketRoot.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Theorem phi_read w md ge c f st locals cs l p m fuel b d k pairs n :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  PacketRoot.Generic.ready w md c ->
  reached md ge c (mkLConfig (mkLFrame f st locals None (Enter l (Some p))) cs m fuel) ->
  find_block l (fn_blocks f) = Some b -> In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
  exists x, lookup n (view (lo_place (layout_of md) f) st) = Some x /\
    forall j, In (n,j) (function_temps f) -> word_at_class j x = Some x.
Proof.
  intros V Plain Reads [G Env] Ready (z & init & first & _ & Start & Path) B Phi Src.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (M & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & _ & _ & _ & _ &
      (_ & _ & _ & Ptr & Canon) & _).
  destruct (OpenLocated.open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ G M Start _ Path) as (state & Run & Link).
  destruct Start as (fr & s & Frame & Load & -> & ->).
  change (LocatedLive.invariant needed (layout_of md) md state
    (mkLConfig (mkLFrame f st locals None (Enter l (Some p))) cs m fuel)) in Link.
  assert (Initial : state_form md (mkConfig fr [] (call_memory c) z)).
  { refine (bindings_run md ge _ _ _ z _ V G M Env (PacketRoot.Generic.initial_bytes w md c Ready) Ptr Canon _ _ (rt_refl _ _ _)).
    now exists fr. }
  assert (End : LocatedMemory.canonical_memory (c_mem state) /\ state_form md state).
  { pose proof (PacketRoot.Generic.initial_bytes w md c Ready) as Bytes.
    change (LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) z))) in Bytes.
    clear -Run Initial Bytes V G Env. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
    destruct (IHRun1 Initial Bytes). now apply IHRun2. }
  destruct (proj2 (proj2 (proj2 End))) as (Bound & D & R & Present).
  inversion Link; subst. cbn [fr_fn fr_at fr_env c_frame] in Bound,R,Present.
  match goal with A : agree _ _ _ |- _ => rewrite <- (A n) end.
  - specialize (Present n (incoming_name _ _ _ _ _ _ _ _ _ R B Phi Src)).
    destruct (lookup n _) as [x|] eqn:Read; [|contradiction]. exists x. split; [reflexivity|].
    intros j Member. specialize (Bound n j x Member Read). apply canonical_at_class.
    destruct j,x; first [exact Bound|exact I].
  - split; [eapply incoming_name; eassumption|eapply LocatedNeed.source; eassumption].
Qed.

(** When both names use the same home, the machine leaves the store alone. *)
Lemma silent_phis w md ge c f st locals cs l p m fuel b :
  let pm := lo_place (layout_of md) f in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  PacketRoot.Generic.ready w md c -> In (IFunc f) md ->
  reached md ge c (mkLConfig (mkLFrame f st locals None (Enter l (Some p))) cs m fuel) ->
  find_block l (fn_blocks f) = Some b -> forallb (coalesced pm p) (b_phis b) = true ->
  exists e, phis_env ge (b_phis b) (Some p) (view pm st) = Some e /\
    writes pm (map Single.phi_name (b_phis b)) (view pm st) e st st.
Proof.
  intros pm V Plain Reads Env Ready M Reach Found All.
  assert (Inventory : pm_temps pm = function_temps f) by (unfold pm,layout_of; apply allocated_inventory).
  assert (Unique : NoDup (map fst (pm_temps pm))) by (rewrite Inventory; exact (valid_function_temps md f V M)).
  destruct (bind_all ge pm st st p (b_phis b)) as (e & End & Bound).
  - intros d k pairs Member. apply forallb_forall with (x:=Phi d k pairs) in All; [|exact Member].
    unfold coalesced in All. destruct (lookup p pairs) as [[n| |]|] eqn:Pair; try discriminate.
    rewrite !andb_true_iff in All. destruct All as [[[Src Dst] Home] Lower].
    apply member_class in Src,Dst. apply SelectHomes.same_home_eq in Home.
    destruct (phi_read w md ge c f st locals cs l p m fuel b d k pairs n V Plain Reads Env Ready Reach Found Member Pair)
      as (x & Read & Class). fold pm in Read. exists (Tmp n),x. split; [reflexivity|]. split.
    + cbn [value_x]. rewrite Read. apply Class. now rewrite <- Inventory.
    + intros j J. rewrite (unique_class _ d j k Unique J Dst), <- Read.
      rewrite (view_read pm st n (read_temp pm st n k) (in_map fst _ _ Src)
        ltac:(intros q Q; now rewrite (unique_class _ n q k Unique Q Src))).
      unfold read_temp. rewrite Home. destruct k; try reflexivity. apply SelectHomes.same_home_eq in Lower. now rewrite Lower.
  - exists e. split; [exact End|]. split; [|reflexivity].
    intros n k T Write. destruct (Bound n k T) as [R|[Miss Same]]; tauto.
Qed.

(** A register shuffle implements the simultaneous assignments before
    the machine reaches the destination label. *)
Theorem phi_enter w md ge c entry x st locals cs p l m fuel b u v :
  let f := fn x in let rc := context x in let pm := allocated_placement f (lowered x) rc in
  let ms := moves_for pm rc p (b_phis b) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  PacketRoot.Generic.ready w md c -> In x (items md) -> fuel < 0 -> find_block l (fn_blocks f) = Some b ->
  complete pm rc p (b_phis b) = true -> independent ms = true ->
  reached md ge c (enter_at f st locals cs p (To l) m fuel) ->
  SelectRep.active md entry (enter_at f st locals cs p (To l) m fuel) u -> unchanged u v ->
  (forall r, get_reg S64 (home_register r) v = simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) ms (PmReg r)) ->
  let next := at_inst f (after_moves st u ms) locals cs l (b_insts b) (b_jump b) m (fuel-1) in
  local_path ge (layout_of md) [] (enter_at f st locals cs p (To l) m fuel) next /\ SelectRep.active md entry next v.
Proof.
  intros f rc pm ms V Plain Reads Env Ready X Neg Found All Check Reach (pl & r & Plan & Ctx & Body) Same Sim next.
  destruct (item_facts _ _ X) as (At & _ & P & R & _). fold f in P,R,At. fold rc in R.
  change (lower_function (module_symbols md) f = Some pl) in Plan. rewrite P in Plan. injection Plan as <-.
  change (allocated_context (module_symbols md) f (lowered x) = Some r) in Ctx. rewrite R in Ctx. injection Ctx as <-.
  assert (Home : function_placement (module_symbols md) f = pm) by (unfold function_placement; now rewrite P,R).
  change (body (function_placement (module_symbols md) f) rc entry st u) in Body.
  rewrite Home in Body.
  assert (Unique : NoDup (map fst (pm_temps pm))) by (apply (valid_function_temps md f V); eapply nth_error_In; exact At).
  destruct (phi_writes ge pm rc _ _ _ p _ Unique (body_homes _ _ _ _ _ Body) All Check) as (e & Phis & Writes).
  - intros d k pairs n Member Pair. rewrite <- Home. destruct (phi_read w md ge c f st locals cs l p m fuel b d k pairs n
      V Plain Reads Env Ready Reach Found Member Pair) as (word & Read & _).
    change (lookup n (view (lo_place (layout_of md) f) st) <> None). rewrite Read. discriminate.
  - split.
    + apply rt_step. split.
      2: { split; [reflexivity|]. split; [reflexivity|]. intros name Class Def. cbn [enter_at lc_frame lf_fn lf_at point_defs edge_label] in Def.
           rewrite Found in Def. apply in_map_iff in Def as ([d k pairs] & Eq & Member). cbn in Eq. subst d.
           unfold complete in All. apply forallb_forall with (x:=Phi name k pairs) in All; [|exact Member].
           destruct (assignment _ _ _ _) as [mv|] eqn:Move; [|discriminate].
           destruct (assigned _ _ _ _ _ _ _ Move) as (_ & _ & _ & _ & _ & Width & Decl & _).
           pose proof (unique_class _ _ _ _ Unique Decl Class). destruct Width; congruence. }
      eapply lstep_local with (s0:=st) (s1:=st) (s2:=after_moves st u ms)
        (c':=mkConfig (Semantics.mkFrame f e locals None (Exec l (b_insts b) (b_jump b))) (callers_of (layout_of md) cs) m (fuel-1));
        try apply loses_same; try reflexivity.
      * apply step_next. cbn -[find_block view phis_env function_placement].
        rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found. cbn -[view phis_env function_placement]. now rewrite Home,Phis.
      * cbn -[find_block view function_placement]. rewrite Found. cbn -[view function_placement]. now rewrite Home.
    + exists (lowered x),rc. split; [exact P|]. split; [exact R|].
      change (body (function_placement (module_symbols md) f) rc entry (after_moves st u ms) v).
      rewrite Home. exact (phi_body pm rc _ st u p (b_phis b) v Body Same Sim).
Qed.
