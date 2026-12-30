(** A [[phi]] reads the value on the incoming edge, before any of
    the block's results overwrite their homes. The operand theorem
    for ordinary instructions covers only the next instruction. We
    use the allocator's live sets at block entry instead. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics Dominance.
From Backend Require Import Abi Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage
  LocatedSlots LocatedSharedCaps LocatedTyped Gimso SelectRep SelectInv SelectTyped SelectDriver
  Plan Layout RegsProof Amd64Word Amd64Machine Amd64AllocatedHome SelectGoto SelectHeap SelectMoves
  SelectCopy SelectJump Amd64Flow Amd64ProcedureLoop Amd64AuditCompiler Amd64Labels SelectWindows SelectLayout
  SelectEdges Amd64StaticUsesLines Amd64Survives Amd64Compiled Asm Emit Amd64File Amd64Procedure
  Amd64AuditDecode Amd64LoopGuard SelectFile SelectBranch Fuse SelectRouting.
From Backend Require LocatedMemory LocatedResult LocatedBindings SelectRuntime SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma incoming_name f D l p b d k pairs n : LocatedLive.ready f D (Enter l (Some p)) ->
  find_block l (fn_blocks f) = Some b -> In (Phi d k pairs) (b_phis b) ->
  lookup p pairs = Some (Tmp n) -> D n.
Proof.
  intros R B Phi Src. inversion R; subst.
  match goal with H : forall b, _ -> LocatedLive.incoming _ _ _ |- _ => exact (H b B p d k pairs n eq_refl Phi Src) end.
Qed.

Lemma incoming_present w md ge c fr fuel state : validated md -> program_environment md ge ->
  SelectRuntime.ready w md c -> call_frame (call_function c) (call_arguments c) = Some fr ->
  OpenIR.open_reachable LinkedIR.E_boundary ge (mkConfig fr [] (call_memory c) fuel) state ->
  LocatedBindings.bindings (fr_fn (c_frame state)) (fr_env (c_frame state)) /\
  exists D, LocatedLive.ready (fr_fn (c_frame state)) D (fr_at (c_frame state)) /\ LocatedBindings.present (fr_env (c_frame state)) D.
Proof.
  intros V [G Env] Ready Frame Path.
  destruct (argument_bounds _ _ _ V Ready) as (M & Ptr & A).
  assert (Init : LocatedBindings.state_form md (mkConfig fr [] (call_memory c) fuel)).
  { split; [exact I|]. eapply (LocatedBindings.entry_form md _ (call_arguments c,call_arguments c) fr V M); [|exact Frame].
    cbn [fst]. pose proof (Forall2_length A) as Len. rewrite length_map in Len. rewrite firstn_all2 by now rewrite Len.
    clear -Ptr A. induction A; [constructor|]. inversion Ptr; subst. constructor; [|auto].
    destruct H as [C _]. destruct x,y; first [exact C|assumption]. }
  pose proof (SelectRuntime.initial_bytes w md c Ready) as Mem.
  assert (End : canonical_memory (c_mem state) /\ LocatedBindings.state_form md state).
  { change (canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel))) in Mem.
    clear Frame. induction Path.
    - eapply SelectTyped.import_step; eassumption.
    - auto.
    - destruct (IHPath1 Init Mem) as [Bytes State]. now apply IHPath2. }
  exact (proj2 (proj2 (proj2 End))).
Qed.

Theorem phi_read w md ge c f st locals cs l p m fuel b d k pairs n :
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c ->
  reached md ge c (mkLConfig (mkLFrame f st locals None (Enter l (Some p))) cs m fuel) ->
  find_block l (fn_blocks f) = Some b -> In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
  exists x, lookup n (view (lo_place (layout_of md) f) st) = Some x /\
    forall j, In (n,j) (function_temps f) -> word_at_class j x = Some x.
Proof.
  intros V Plain Reads [G Env] Ready (z & init & first & _ & Start & Path) B Phi Src.
  destruct (SelectRuntime.ready_at _ _ _ Ready) as [[M _] _].
  destruct (OpenLocated.open_allocated_run _ _ V Plain Reads _ _ _ _ _ _ _ G M Start _ Path) as (state & Run & Link).
  destruct Start as (fr & s & Frame & Load & -> & ->).
  change (LocatedLive.invariant needed (layout_of md) md state
    (mkLConfig (mkLFrame f st locals None (Enter l (Some p))) cs m fuel)) in Link.
  destruct (incoming_present w _ ge c fr z state V (conj G Env) Ready Frame Run) as (Bound & D & R & Present).
  inversion Link; subst. cbn [fr_fn fr_at fr_env c_frame] in Bound,R,Present.
  match goal with A : agree _ _ _ |- _ => rewrite <- (A n) end.
  - specialize (Present n (incoming_name _ _ _ _ _ _ _ _ _ R B Phi Src)).
    destruct (lookup n _) as [x|] eqn:Read; [|contradiction]. exists x. split; [reflexivity|].
    intros j Member. specialize (Bound n j x Member Read). apply canonical_at_class.
    destruct j,x; first [exact Bound|exact I].
  - split; [eapply incoming_name; eassumption|eapply LocatedNeed.source; eassumption].
Qed.

(** ## Simultaneous bindings

    All inputs come from the store on the incoming edge. A later
    binding can replace a name in the output environment without
    changing the value that an earlier register supplied. *)
Definition input pm k v := match v with
  | Const n => Some (PsConst n)
  | Tmp n => match pm_home pm n with
    | HReg r => if existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps pm)
                then Some (PsLoc (PmReg r)) else None
    | _ => None end
  | _ => None end.

Definition assignment pm rc p ph := let '(Phi d k pairs) := ph in
  match pm_home pm d, lookup p pairs with
  | HReg r, Some v =>
      if (class_eqb k W || class_eqb k L) &&
        existsb (fun nk => name_eqb d (fst nk) && class_eqb k (snd nk)) (pm_temps pm) &&
        (negb (hreg_callee_saved r) || existsb (fun rd => hreg_eqb r (fst rd)) (rc_saves rc))
      then option_map (mkPMove (class_eqb k W) false (PmReg r)) (input pm k v) else None
  | _,_ => None end.

Definition moves_for pm rc p ps := flat_map (fun ph => match assignment pm rc p ph with
  | Some mv => [mv] | None => [] end) ps.

Definition complete pm rc p ps := forallb (fun ph => match assignment pm rc p ph with
  | Some _ => true | None => false end) ps.

Lemma member_class pm n k : existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps pm) = true ->
  In (n,k) (pm_temps pm).
Proof.
  intros H. apply existsb_exists in H as ([t j] & Member & Check). apply andb_true_iff in Check as [N K].
  cbn [fst snd] in N,K. apply name_eqb_true in N. subst t. now destruct j,k; try discriminate.
Qed.

Lemma assigned pm rc p d k pairs mv : assignment pm rc p (Phi d k pairs) = Some mv ->
  exists r v src, pm_home pm d = HReg r /\ lookup p pairs = Some v /\ (k = W \/ k = L) /\
    In (d,k) (pm_temps pm) /\ (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)) /\
    input pm k v = Some src /\ mv = mkPMove (class_eqb k W) false (PmReg r) src.
Proof.
  unfold assignment. destruct (pm_home pm d) as [r| |],(lookup p pairs) as [v|]; try discriminate.
  destruct (_ && _) eqn:Test; [|discriminate]. destruct (input pm k v) as [src|] eqn:I; [|discriminate].
  injection 1 as <-. rewrite !andb_true_iff in Test. destruct Test as [[K Member] Saved].
  exists r,v,src. split; [reflexivity|]. split; [reflexivity|]. split; [destruct k; discriminate || auto|].
  split; [now apply member_class|]. split; [|auto]. intro CS. apply orb_true_iff in Saved as [Free|Saved].
  - destruct r; cbn in CS,Free; intuition discriminate.
  - apply existsb_exists in Saved as ([q off] & Here & Eq). exists off. cbn [fst] in Eq.
    assert (r = q) by (destruct r,q; discriminate || reflexivity). now subst q.
Qed.

(** We build the output environment in source order. The read back
    from the final store must agree for each binding, while every
    other name keeps its previous lookup. *)
Lemma bind_all ge pm st last p ps :
  (forall d k pairs, In (Phi d k pairs) ps -> exists v x, lookup p pairs = Some v /\
    value_x ge (view pm st) k v = Some x /\
    forall j, In (d,j) (pm_temps pm) -> read_temp pm last d j = Some x) ->
  exists e, phis_env ge ps (Some p) (view pm st) = Some e /\
    forall n k, In (n,k) (pm_temps pm) ->
      read_temp pm last n k = lookup n e \/ (~ In n (map Single.phi_name ps) /\ lookup n e = lookup n (view pm st)).
Proof.
  unfold phis_env. generalize (view pm st) as initial. intros initial.
  generalize initial at 3 4 as acc. induction ps as [|[d k pairs] ps IH]; intros acc All.
  - exists acc. split; [reflexivity|]. intros n j M. right. split; [auto|reflexivity].
  - destruct (All d k pairs (or_introl eq_refl)) as (v & x & Pair & Value & Read).
    cbn [fold_left]. rewrite Pair. cbn -[value_x]. rewrite Value.
    destruct (IH (put d x acc) ltac:(intros; apply All; now right)) as (e & End & Bound).
    exists e. split; [exact End|]. intros n j M. destruct (Bound n j M) as [New|[Miss Same]]; [auto|].
    rewrite lookup_put_name in Same. destruct (name_eqb n d) eqn:Eq.
    + apply name_eqb_true in Eq. subst n. left. rewrite Same. now apply Read.
    + right. split; [|exact Same]. apply name_eqb_false in Eq. intros [Bad|Bad]; [now elim Eq|contradiction].
Qed.

(** A [[phi]] can reuse a register without a move when the input and
    result have the same class. Narrowing an L to a W changes how
    we read the register. For a pointer we also check that the
    [[capability]] stays in the same slot. *)
Definition coalesced pm p ph := let '(Phi d k pairs) := ph in
  match lookup p pairs with
  | Some (Tmp n) =>
      existsb (fun nk => name_eqb n (fst nk) && class_eqb k (snd nk)) (pm_temps pm) &&
      existsb (fun nk => name_eqb d (fst nk) && class_eqb k (snd nk)) (pm_temps pm) &&
      SelectHomes.same_home (pm_home pm d) (pm_home pm n) &&
      match k with P => SelectHomes.same_home (pm_lower pm d) (pm_lower pm n) | _ => true end
  | _ => false end.

Lemma silent_phis w md ge c f st locals cs l p m fuel b :
  let pm := lo_place (layout_of md) f in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> In (IFunc f) md ->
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

Definition result_bits u mv := eval_pm_src (fun _ => 0) (pm_mach_env (snapshot u)) (pmv_half mv) (pmv_src mv).

Definition after_moves (st : store) u ms : store := fun h => match h with
  | HReg r => match find_pmove_dst (PmReg r) ms with
    | Some mv => integer_cell (if pmv_half mv then W else L) (result_bits u mv)
    | None => st h end
  | _ => st h end.

Lemma move_origin pm rc p ps r mv : find_pmove_dst (PmReg r) (moves_for pm rc p ps) = Some mv ->
  (exists d k, In d (map Single.phi_name ps) /\ In (d,k) (pm_temps pm) /\ pm_home pm d = HReg r) /\
  (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc)).
Proof.
  intro E. apply find_pmove_dst_some in E as [Member Dest]. apply in_flat_map in Member as ([d k pairs] & InP & Found).
  destruct (assignment _ _ _ _) as [m|] eqn:A; [destruct Found as [<-|[]]|contradiction].
  destruct (assigned _ _ _ _ _ _ _ A) as (q & v & src & Home & _ & _ & K & Saved & _ & ->).
  injection Dest as ->. split; [|exact Saved]. exists d,k. split; [|auto]. apply in_map_iff. now exists (Phi d k pairs).
Qed.

Lemma phi_input ge pm rc s st u k v src : NoDup (map fst (pm_temps pm)) ->
  homes pm rc s st u -> (k = W \/ k = L) -> input pm k v = Some src ->
  (forall n, v = Tmp n -> lookup n (view pm st) <> None) ->
  value_x ge (view pm st) k v = Some (WInt (eval_pm_src (fun _ => 0) (pm_mach_env (snapshot u)) (class_eqb k W) src)).
Proof.
  intros Unique Homes K. destruct v as [n|i|]; [|injection 1 as <-; destruct K as [->| ->]; reflexivity|discriminate].
  unfold input. destruct (pm_home pm n) as [r| |] eqn:H; try discriminate. destruct (existsb _ _) eqn:T; [|discriminate].
  injection 1 as <-. intro Present. specialize (Present n eq_refl). apply member_class in T.
  destruct (lookup n (view pm st)) as [x|] eqn:X; [|contradiction].
  assert (Read : read_temp pm st n k = Some x).
  { rewrite <- X. symmetry. apply view_read; [exact (in_map fst _ _ T)|].
    intros j J. now rewrite (unique_class _ n j k Unique J T). }
  pose proof (proj2 (Homes n k (HReg r) T (or_introl (eq_sym H)))) as Enc.
  rewrite <- H in Enc. rewrite (integer_read pm st n k x _ K Read Enc) in X.
  destruct K as [->| ->]; [exact (integer_operand ge _ n true _ X)|exact (integer_operand ge _ n false _ X)].
Qed.

Lemma phi_writes ge pm rc s st u p ps :
  let ms := moves_for pm rc p ps in
  NoDup (map fst (pm_temps pm)) -> homes pm rc s st u -> complete pm rc p ps = true ->
  independent ms = true ->
  (forall d k pairs n, In (Phi d k pairs) ps -> lookup p pairs = Some (Tmp n) -> lookup n (view pm st) <> None) ->
  exists e, phis_env ge ps (Some p) (view pm st) = Some e /\
    writes pm (map Single.phi_name ps) (view pm st) e st (after_moves st u ms).
Proof.
  intros ms Unique Homes All Check Present.
  destruct (independent_wf ms u Check) as (_ & Distinct & _).
  destruct (bind_all ge pm st (after_moves st u ms) p ps) as (e & End & Reads).
  - intros d k pairs Member. unfold complete in All. apply forallb_forall with (x:=Phi d k pairs) in All; [|exact Member].
    destruct (assignment _ _ _ _) as [mv|] eqn:A; [|discriminate].
    assert (InM : In mv ms) by (apply in_flat_map; exists (Phi d k pairs); split; [exact Member|rewrite A; now left]).
    pose proof (find_pmove_dst_in ms mv Distinct InM) as Found.
    destruct (assigned _ _ _ _ _ _ _ A) as (r & v & src & Home & Pair & K & T & _ & Input & Eq).
    exists v,(WInt (result_bits u mv)). split; [exact Pair|]. split.
    + rewrite Eq. eapply phi_input; [exact Unique|exact Homes|exact K|exact Input|].
      intros n ->. exact (Present d k pairs n Member Pair).
    + intros j J. rewrite (unique_class _ d j k Unique J T). subst mv. cbn [pmv_dst] in Found.
      destruct K as [->| ->]; unfold read_temp,after_moves; now rewrite Home,Found.
  - exists e. split; [exact End|]. split.
    + intros n k T Write. destruct (Reads n k T) as [R|[Miss Same]]; tauto.
    + intros [r| |] Free; try reflexivity. unfold after_moves. destruct (find_pmove_dst _ _) as [mv|] eqn:E; [|reflexivity].
      destruct (move_origin _ _ _ _ _ _ E) as [(d & k & Def & T & H) _]. now elim (Free d k T (or_introl Def) (or_introl (eq_sym H))).
Qed.

(** A register permutation leaves the heap and stack alone. The
    destination check also protects every unsaved callee register. *)
Lemma phi_body pm rc s st u p ps v :
  let ms := moves_for pm rc p ps in
  body pm rc s st u -> unchanged u v ->
  (forall r, get_reg S64 (home_register r) v = simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) ms (PmReg r)) ->
  body pm rc s (after_moves st u ms) v.
Proof.
  intros ms [Homes (BP & SP & TP & Rest & Words)] (Bytes & Map & Base & Stack) Sim. constructor.
  - intros n k h T H. specialize (Homes n k h T H). destruct h as [r|d|]; [|unfold contents; now rewrite Bytes|exact I].
    split; [exact (proj1 Homes)|]. rewrite Sim. unfold after_moves,simul_pmoves.
    destruct (find_pmove_dst _ _) as [mv|]; [|exact (proj2 Homes)].
    unfold result_bits. destruct (pmv_half mv), (pmv_src mv); try reflexivity; apply wrap_wrap.
  - split; [congruence|]. split; [congruence|]. split; [exact TP|]. split; [|now rewrite Bytes].
    intros r CS Miss. rewrite Sim. unfold simul_pmoves. destruct (find_pmove_dst _ _) as [mv|] eqn:E; [|now apply Rest].
    destruct (proj2 (move_origin _ _ _ _ _ _ E) CS) as [off H]. now elim (Miss off).
Qed.

(** We can enter a block as soon as all the edge moves finish. The
    same proof applies when the compiler emits a jump and when it
    places the destination immediately after its predecessor. *)
Theorem phi_enter w md ge c entry x st locals cs p l m fuel b u v :
  let f := fn x in let rc := context x in let pm := allocated_placement f (lowered x) rc in
  let ms := moves_for pm rc p (b_phis b) in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> In x (items md) -> fuel < 0 -> find_block l (fn_blocks f) = Some b ->
  complete pm rc p (b_phis b) = true -> independent ms = true ->
  reached md ge c (enter_at f st locals cs p (To l) m fuel) ->
  active md entry (enter_at f st locals cs p (To l) m fuel) u -> unchanged u v ->
  (forall r, get_reg S64 (home_register r) v = simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) ms (PmReg r)) ->
  let next := at_inst f (after_moves st u ms) locals cs l (b_insts b) (b_jump b) m (fuel-1) in
  local_path ge (layout_of md) [] (enter_at f st locals cs p (To l) m fuel) next /\ active md entry next v.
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

(** ## The last line of an edge

    The processor finishes every move before it enters the next block.
    We take the corresponding IR step at the jump or, if the blocks
    are adjacent, at the next block's label. *)
Section Edge.
Context {OutsideStep : OpenIR.effect}.
Context (os : list (list (list line))) (md : Syntax.module).
Hypothesis Unique : unique_labels (output_lines os) = true.

Lemma target_site x l b : In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  find_block l (fn_blocks (fn x)) = Some b ->
  exists pc locs rest, label_pc (output_lines os) (block_label (rc_cx (context x)) l) = Some pc /\
    ordinary_cut os md pc /\ b_insts b = locs ++ rest /\ prepared_insts locs = [] /\
    forall st locals cs m fuel, exists y, site os md y (at_inst (fn x) st locals cs l rest (b_jump b) m fuel) pc.
Proof.
  intros X Listed Found.
  assert (Name : In b (fn_blocks (fn x)) /\ b_label b = l).
  { clear -Found. revert Found. induction (fn_blocks (fn x)) as [|v vs IH]; [discriminate|].
    cbn [find_block]. destruct (name_eqb _ _) eqn:N.
    - injection 1 as <-. split; [now left|now apply name_eqb_true].
    - intro H. specialize (IH H). split; [right|]; tauto. }
  destruct Name as [Member <-]. destruct (In_nth_error _ _ Member) as [n At].
  destruct (item_facts _ _ X) as (_ & _ & Lower & _). pose proof (lower_aligned _ _ _ Lower) as Align.
  destruct (block_groups _ _ _ _ Align At) as (dst & gs & E & Aligned).
  destruct (resolve_block _ _ _ _ _ Listed Align n b None O Unique At) as (Label & _).
  pose proof (suffix_site os md _ X Listed n b dst [] gs At E Aligned) as Here.
  cbn [flat_map app] in Here. rewrite Nat.add_0_r, <- (proj1 (proj2 (proj2 Aligned))) in Here.
  destruct Here as (Cut & locs & rest & Insts & Empty & Site).
  eexists. exists locs,rest. split; [exact Label|]. split; [exact Cut|]. split; [exact Insts|]. split; [exact Empty|].
  intros. now apply Site.
Qed.

Context {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Let lo := layout_of md.

Lemma edge_prefix_by {result : FileCall.exit_contract} x n eb b gs l j c curr u inv (post : machine -> Prop) :
  let lines := redge_moves (context x) (eb_label eb) (To l) "j"%string in
  let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) inv c in
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  SelectDriver.action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump (JGoto (To l))) ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb gs ->
  placed_at (output_lines os) (start os x) (emitted x) -> resumes os md x = [] -> emitted x <> [] ->
  (placed_at (output_lines os) (start os x) lines ->
    (forall k, (start os x < k <= start os x + List.length lines)%nat -> cuts os md k = false) ->
    (forall v, post v -> run false curr (start os x + List.length lines)%nat v) -> run false curr (start os x) u) ->
  label_pc (output_lines os) (block_label (rc_cx (context x)) l) = Some j ->
  (forall v, post v ->
    exists next, lreachable ge lo curr next /\ run (cuts os md j) next j v) ->
  run false curr (start os x) u.
Proof.
  intros lines run X Listed Act Jump E Aligned Here No Nonempty Check Label End.
  set (fall := to_next (To l) (following (lowered x) n)).
  set (name := block_label (rc_cx (context x)) l).
  assert (Code : emitted x = lines ++ (if fall then [] else [ins0 "jmp"%string [sym name]])).
  { unfold emitted. rewrite Act,Jump. unfold rejump_lines,rpjump_lines,rselected_edge,redge.
    fold fall. destruct fall; [now rewrite app_nil_r|reflexivity]. }
  assert (Inside : forall k, (start os x < k < finish os x)%nat -> cuts os md k = false).
  { intros k Range. apply (window_interior os md x (start os x) k Built X (Nat.le_refl _)).
    unfold window. rewrite No,Nat.sub_diag. exact Range. }
  apply Check.
  - intros k op At. apply Here. rewrite Code,nth_error_app1; [exact At|apply nth_error_Some; congruence].
  - intros k Range. destruct fall eqn:F.
    + rewrite app_nil_r in Code. rewrite <- Code in Range. fold (finish os x) in Range.
      destruct (Nat.eq_dec k (finish os x)) as [->|Ne]; [|apply Inside; lia].
      exact (SelectBranch.next_label os md x n eb (To l) Built X Act E F Nonempty No).
    + apply Inside. unfold finish. rewrite Code,length_app. cbn [List.length]. lia.
  - intros v DoneMoves. destruct (End v DoneMoves) as (next & Path & Done).
    destruct fall eqn:F.
    + rewrite app_nil_r in Code. rewrite <- Code.
      pose proof (SelectEdges.fallthrough _ _ _ _ _ Listed n b eb gs (To l) Unique E Aligned F) as Edge.
      pose proof Aligned as (Name & _ & _ & Body & _).
      unfold jump_pc,group_lines,SelectLayout.jump_lines in Edge. rewrite length_app, <- Body,Name in Edge.
      cbn [List.length] in Edge. rewrite Nat.add_succ_r in Edge. destruct Edge as [At Target].
      change (label_pc (output_lines os) name = Some j) in Label. fold name in Target.
      unfold start,emitted. rewrite Act. unfold name in Label,Target. cbn [edge_label] in Target.
      rewrite Label in Target. injection Target as Eq. subst j. eapply routed_label; [exact At|exact Path|exact Done].
    + assert (At : nth_error (output_lines os) (start os x + List.length lines)%nat = Some (ins0 "jmp"%string [sym name])).
      { apply Here. rewrite Code,nth_error_app2,Nat.sub_diag; [reflexivity|lia]. }
      eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
      * exists (Basic (Amd64AuditDecode.Jump None name)). split; [reflexivity|].
        intros addr size need Touch. rewrite file_attempted_basic in Touch. discriminate.
      * intro h. assert (Go : file_step a h (start os x + List.length lines)%nat (ins0 "jmp"%string [sym name]) v = Some (Go j,v)).
        { change (option_map (fun k => (Go k,v)) (label_pc (output_lines os) name) = Some (Go j,v)). unfold name. now rewrite Label. }
        unfold ins0 in Go. rewrite Go. now exists next.
Qed.

Lemma edge_run_by {result : FileCall.exit_contract} x n eb b gs l ms j c curr u inv :
  let lines := redge_moves (context x) (eb_label eb) (To l) "j"%string in
  let run := run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) inv c in
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) ->
  SelectDriver.action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump (JGoto (To l))) ->
  nth_error (allocated_blocks (lowered x)) n = Some eb -> aligned (lowered x) b eb gs ->
  placed_at (output_lines os) (start os x) (emitted x) -> resumes os md x = [] -> emitted x <> [] ->
  checked_moves ms lines = true -> label_pc (output_lines os) (block_label (rc_cx (context x)) l) = Some j ->
  (forall v, unchanged u v -> (forall r, get_reg S64 (home_register r) v =
    simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) ms (PmReg r)) ->
    exists next, lreachable ge lo curr next /\ run (cuts os md j) next j v) ->
  run false curr (start os x) u.
Proof.
  intros lines run X Listed Act Jump E Aligned Here No Nonempty Check Label End.
  refine (edge_prefix_by x n eb b gs l j c curr u inv (fun v => unchanged u v /\ forall r,
    get_reg S64 (home_register r) v = simul_pmoves (fun _ => 0) (pm_mach_env (snapshot u)) ms (PmReg r))
    X Listed Act Jump E Aligned Here No Nonempty _ Label _).
  - intros At Inside Next. eapply parallel_moves_by; [exact Check|exact At|exact Inside|]. intros; apply Next; auto.
  - intros v [Same Sim]. now apply End.
Qed.
End Edge.

Definition edge_prefix {OutsideStep : OpenIR.effect} os md unique {rt : linkage} (a : addresses rt (output_lines os)) ge hs built {result : FileCall.exit_contract} :=
  @edge_prefix_by OutsideStep os md unique rt a ge (FileRun a hs) built result.
Definition edge_run {OutsideStep : OpenIR.effect} os md unique {rt : linkage} (a : addresses rt (output_lines os)) ge hs built {result : FileCall.exit_contract} :=
  @edge_run_by OutsideStep os md unique rt a ge (FileRun a hs) built result.
