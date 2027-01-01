(** A converted variadic function tests a word in its private [[frame]].
    Each arm can shuffle registers for the destination's [[phi]] nodes.
    A poll still needs a separate rule for the runtime call. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64ProcedureLoop Amd64Labels Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectEdges SelectFragment
  SelectCopy SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectFamilies SelectRouting
  SelectTerms SelectPhiBindings SelectLiveness Amd64Step Amd64Asm Amd64Procedure Amd64LoopGuard Amd64AuditDecode
  Amd64Survives SelectIdentity.
From Backend Require SelectLocalJump SelectLocalPrefix SelectRuntime SelectFused PacketTransfer RootRoutes
  SelectLetRoute Amd64EmitFusion BufferEntry ConvertedLive ConvertedCut ConvertedDelivery RemoteReplay MissEntry
  ProviderRoot SelectRun SelectPhi SelectGoto RootPhi SelectEdgeState SelectHomes LocatedBindings
  LocatedMemory LocatedNeed LocatedLive LocatedCuts PacketRun SelectTyped BufferBody LinkedIR
  RootCompare SelectPair SelectFlags EmitOps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition direct x eb t tag :=
  match t, find_block (edge_label t) (fn_blocks (fn x)) with
  | To _, Some b => match pointers (b_phis b) with
    | [] => let pm := placement_of x in let rc := context x in let p := eb_label eb in
        simple_edge x eb t tag ||
        (SelectPhi.complete pm rc p (b_phis b) &&
         SelectGoto.checked_moves (SelectPhi.moves_for pm rc p (b_phis b)) (redge_moves rc p t tag))
    | _ => false end
  | _,_ => false end.

Definition plain x := match action x with
  | Terminator n eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto t)) => to_next t (following (lowered x) n) && direct x eb t "j" &&
        match redge_moves (context x) (eb_label eb) t "j" with [] => true | _ => false end
    | EJumpPlain (PJump (JBranch src t f)) => integer_source x W src && direct x eb t "t" &&
        direct x eb f "f" && SelectFused.runtime_only x
    | _ => false end
  | _ => false end.

Definition fused x := fam_fused x && match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpCmp _ _ _ _ t f => direct x eb t "t" && direct x eb f "f"
    | _ => false end
  | _ => false end.

Definition accepts x := plain x || fused x.

(** The caller can describe the same private frame with different entry
    states. Its base pointer fixes the address of every stack slot, and
    its untouched bytes still hold all the saved registers. *)
Lemma same_frame md s t l u next v : active md s l u -> active md t l u -> active md s next v ->
  lf_fn (lc_frame next) = lf_fn (lc_frame l) -> bytes v = bytes u -> active md t next v.
Proof.
  unfold active. intros (p & r & P & R & B) (q & k & Q & K & C) (z & h & Z & H & D) Fn Bytes.
  rewrite Fn in Z,H,D |- *.
  rewrite P in Q,Z. injection Q as <-. injection Z as <-. rewrite R in K,H. injection K as <-. injection H as <-.
  destruct B as [_ [Bp [_ [_ [Old _]]]]]. destruct C as [_ [Cp [_ [_ [New Save]]]]].
  destruct D as [Homes [Base [Sp [Thread [Now _]]]]]. assert (Eq : stack s = stack t) by lia.
  exists p,r. split; [exact P|]. split; [exact R|]. constructor.
  - intros n cls loc InN Occupy. specialize (Homes n cls loc InN Occupy). destruct loc; unfold contents,at_slot in *; now rewrite ?Eq in *.
  - unfold at_slot in *. rewrite Eq in Base,Sp. split; [exact Base|]. split; [exact Sp|]. split; [exact Thread|].
    split; [intros reg A F; rewrite Now,<- Old,New by assumption; reflexivity|now rewrite Bytes].
Qed.

Section Branch.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site) (K : SelectFootprint.tracked).
Let lo := layout_of md.
Let initial := ConvertedCut.initial E w md os a mode ge c ys call.
Let result := ConvertedDelivery.returned E w ge call.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Program : program_ok md ge.

(** At block entry, the next instruction does not name the inputs of
    a phi. The allocator's live set still includes each input selected
    by this predecessor, so we can recover it from the packet replay. *)
Lemma incoming ro words rc f st locals cs dst p m fuel b d k pairs n :
  MissEntry.entry w md c K ro call ys words rc ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys (enter_at f st locals cs p (To dst) m fuel) ->
  find_block dst (fn_blocks f) = Some b -> In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
  exists x, lookup n (view (lo_place lo f) st) = Some x /\
    forall j, In (n,j) (function_temps f) -> word_at_class j x = Some x.
Proof.
  intros Entry Replay B Phi Src. pose proof Program as (V & Plain & Reads & [G Env]).
  pose proof (ConvertedLive.parameters _ _ _ _ _ _ _ _ _ Entry) as Params.
  destruct Entry as ((M & _ & _ & Body & _) & _).
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (z & fr & init & _ & Frame & Load & Path).
  destruct (PacketRun.packet_run _ _ V Plain Reads ge _ (ys,call_arguments c) _ _ _ _ G M Frame Load _ Path)
    as (state & Run & Link & _).
  assert (Initial : LocatedBindings.state_form md (mkConfig fr [] (call_memory c) z)).
  { split; [exact I|exact (LocatedBindings.entry_form md _ (ys,call_arguments c) fr V M Params Frame)]. }
  assert (Bytes : LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) z)))
    by exact (BufferBody.memory_ok _ _ _ Body).
  assert (Valid : LocatedMemory.canonical_memory (c_mem state) /\ LocatedBindings.state_form md state).
  { clear -Run V G Env Initial Bytes. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
    destruct (IHRun1 Initial Bytes). now apply IHRun2. }
  destruct Valid as [_ (_ & _ & Bound & D & R & Present)].
  change (LocatedLive.invariant LocatedNeed.needed lo md state (enter_at f st locals cs p (To dst) m fuel)) in Link.
  inversion Link; subst. cbn [fr_fn fr_at fr_env c_frame edge_label] in Bound,R,Present.
  match goal with A : LocatedLive.agree _ _ _ |- _ => rewrite <- (A n) end.
  - specialize (Present n (SelectPhi.incoming_name _ _ _ _ _ _ _ _ _ R B Phi Src)).
    destruct (lookup n _) as [x|] eqn:Read; [|contradiction]. exists x. split; [reflexivity|].
    intros j Member. specialize (Bound n j x Member Read). apply canonical_at_class.
    destruct j,x; first [exact Bound|exact I].
  - split; [eapply SelectPhi.incoming_name; eassumption|eapply LocatedNeed.source; eassumption].
Qed.

Lemma arm ro words rc x eb t tag base stop next s curr pc u :
  MissEntry.entry w md c K ro call ys words rc -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> direct x eb t tag = true ->
  ConvertedCut.first E w md os a ge c ys c curr pc u -> active md s curr u ->
  (forall j, (base < j < stop)%nat -> cuts os md j = false) ->
  (forall j, label_pc (output_lines os) (edge_name (context x) t) = Some j -> to_next t next = true ->
    cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label (edge_name (context x) t)) /\ j = S stop) ->
  exists j, label_pc (output_lines os) (edge_name (context x) t) = Some j /\
    forall st locals cs m fuel v, let mid := enter_at (fn x) st locals cs (eb_label eb) t m fuel in
    fuel < 0 -> (local_objects (fn x) = [] -> locals = []) -> local_path ge lo [] curr mid ->
    bytes v = bytes u -> locals = lf_locals (lc_frame curr) -> pending_locals curr = [] ->
    active md s mid v -> private_effect s curr u mid v ->
    RootRoutes.arm_by (OutsideStep:=E) (result:=result) a mode ge lo (cuts os md) initial c mid base stop v
      (redge_moves (context x) (eb_label eb) t tag) (edge_name (context x) t) j (to_next t next).
Proof.
  intros Entry X Listed Ok First State Inside Fall. unfold direct in Ok.
  destruct t as [dst|]; [|discriminate]. cbn [edge_label] in Ok.
  destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
  destruct (pointers (b_phis b)) eqn:Scalar; [|discriminate].
  destruct (SelectPhi.target_site os md Unique x _ b X Listed Found) as (j & locs & rest & Label & [Cut Begin] & Insts & Empty & Site).
  exists j. split; [exact Label|]. intros st locals cs m fuel v mid Neg Objects Local Bytes Same Pending Mid Eff.
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  set (pm := placement_of x).
  assert (Home : lo_place lo (fn x) = pm).
  { change (function_placement (Abi.module_symbols md) (fn x) = pm). unfold function_placement. now rewrite Plan,Ctx. }
  assert (UniqueNames : NoDup (map fst (pm_temps pm))) by exact (valid_function_temps _ _ (proj1 Program) At).
  pose proof First as (_ & _ & _ & _ & _ & _ & _ & Replay & _).
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Local) as Enter.
  pose proof (fun d k pairs n => incoming _ _ _ _ _ _ _ _ _ _ _ _ d k pairs n Entry Enter Found) as Read.
  rewrite Home in Read.
  set (out := fun last => at_inst (fn x) last locals cs dst rest (b_jump b) m (fuel-1)).
  assert (Finish : forall y last e, bytes y = bytes v -> mapped y = mapped v -> inherits st last ->
    active md s (out last) y -> phis_env ge (b_phis b) (Some (eb_label eb)) (view pm st) = Some e ->
    Located.writes pm (map Single.phi_name (b_phis b)) (view pm st) e st last ->
    exists next, lreachable ge lo mid next /\ run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo
      (cuts os md) initial c (cuts os md j) next j y).
  { intros y last e Byte MapY Keep After Phis Writes. rewrite <- Home in Phis,Writes.
    pose proof (SelectEdgeState.enter_written md ge (fn x) st locals cs (eb_label eb) dst m fuel b last last e
      Neg Found Phis Writes (loses_same _ _)) as Step.
    pose proof (RootPhi.written _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Program) At Found Step) as Entered.
    rewrite Scalar in Entered.
    assert (Land : local_path ge lo [] mid (out last)).
    { eapply rt_trans; [exact Entered|]. rewrite Insts. now apply local_locations. }
    rewrite Bytes in Byte.
    exists (out last). split; [exact (local_run _ _ _ _ _ Land)|]. rewrite Cut. apply as_tree,SelectRun.leaf. left.
    refine (ConvertedLive.advance E w md os a ge c ys curr pc u (out last) j y _ _ _ _ _ Program
      (SelectRuntime.linked_origins _ _ Honest) Entry First (Site _ _ _ _ _) Begin _ _).
    + split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
    + intros inner _ Frame. destruct Eff as (Mem & CS & Store & Map & Fn & _).
      split.
      * exact (same_frame md s _ curr u (out last) y State (here _ _ _ _ _ _ _ _ Frame) After Fn Byte).
      * split; [split; [exact Mem|]; split; [exact CS|]; split; [|split; [now rewrite MapY|]; split; [exact Fn|intros p _;now rewrite Byte]]|].
        { intros h cap Cell Live. destruct (Keep h cap Cell Live) as [src Saved]. exact (Store src cap Saved Live). }
        exists []. split; [eapply rt_trans; eassumption|]. split; [|now apply fixed_slots].
        split; [exact Same|]. split; [|now apply unchanged_words]. rewrite Pending.
        change (SelectLocalPrefix.declarations rest = []).
        pose proof Entry as (_ & _ & _ & _ & _ & No & _). pose proof First as (_ & _ & _ & _ & Name & _).
        change (fn x = lf_fn (lc_frame curr)) in Fn. rewrite <- Name,<- Fn in No.
        rewrite <- (skip_declarations locs rest Empty),<- Insts.
        destruct (SelectLocalPrefix.declarations (b_insts b)) as [|o os'] eqn:D; [reflexivity|].
        assert (In o (local_objects (fn x))).
        { apply in_flat_map. exists b. split; [exact (proj1 (Walk.find_block_in _ _ _ Found))|].
          change (In o (SelectLocalPrefix.declarations (b_insts b))). rewrite D. now left. }
        now rewrite No in H. }
  apply orb_true_iff in Ok as [Silent|Moves].
  - unfold simple_edge in Silent. cbn [edge_label] in Silent. rewrite Found in Silent.
    destruct (redge_moves _ _ _ _); [|discriminate].
    eapply RootRoutes.scheduled_arm_by with (post:=fun y => y = v); [exact Label|exact Inside|apply Fall; exact Label|auto| |].
    + intros k _ _ End. rewrite Nat.add_0_r in End. now apply End.
    + intros y ->. destruct (SelectPhi.bind_all ge pm st st (eb_label eb) (b_phis b)) as (e & End & Bound).
      * intros d k pairs Member. apply forallb_forall with (x:=Phi d k pairs) in Silent; [|exact Member].
        unfold SelectPhi.coalesced in Silent. destruct (lookup _ pairs) as [[n| |]|] eqn:Pair; try discriminate.
        rewrite !andb_true_iff in Silent. destruct Silent as [[[Src Dst] SameHome] Lower].
        apply SelectPhi.member_class in Src,Dst. apply SelectHomes.same_home_eq in SameHome. fold pm in Src,Dst,SameHome,Lower.
        destruct (Read d k pairs n Member Pair) as (val & Get & Class). exists (Tmp n),val. split; [reflexivity|]. split.
        -- cbn [value_x]. rewrite Get. exact (Class k Src).
        -- intros kind T. rewrite (LocatedCuts.unique_class _ d kind k UniqueNames T Dst), <- Get.
           rewrite (LocatedLive.view_read pm st n (read_temp pm st n k) (in_map fst _ _ Src)
             ltac:(intros q Q; now rewrite (LocatedCuts.unique_class _ n q k UniqueNames Q Src))).
           unfold read_temp. rewrite SameHome. destruct k; try reflexivity. apply SelectHomes.same_home_eq in Lower. now rewrite Lower.
      * refine (Finish v st e eq_refl eq_refl _ Mid End _).
        -- intros h cap Cell _. now exists h.
        -- split; [|reflexivity]. intros n k T Write. destruct (Bound n k T) as [R|[Miss SameCell]]; tauto.
  - apply andb_true_iff in Moves as [Complete Check].
    eapply RootRoutes.move_arm_by; [exact Label|exact Check|exact Inside|apply Fall; exact Label|].
    intros y Change Sim. unfold SelectGoto.checked_moves in Check. rewrite !andb_true_iff in Check.
    destruct Mid as (pl & ctx & P0 & C0 & Body). cbn [mid enter_at lc_frame lf_fn lf_store] in P0,C0,Body.
    rewrite Plan in P0. injection P0 as <-. rewrite Ctx in C0. injection C0 as <-.
    change (body (lo_place lo (fn x)) (context x) s st v) in Body. rewrite Home in Body.
    destruct (SelectPhi.phi_writes ge pm (context x) s st v (eb_label eb) (b_phis b) UniqueNames
      (body_homes _ _ _ _ _ Body) Complete (proj1 (proj1 Check))) as (e & Phis & Writes).
    + intros d k pairs n Member Pair. destruct (Read d k pairs n Member Pair) as (val & Get & _). congruence.
    + refine (Finish y _ e (proj1 Change) (proj1 (proj2 Change)) _ _ Phis Writes).
      * intros h cap Cell _. exists h. unfold SelectPhi.after_moves in Cell. destruct h; try assumption.
        destruct (RegsProof.find_pmove_dst _ _) as [mv|]; [destruct (pmv_half mv);discriminate|assumption].
      * exists (lowered x),(context x). split; [exact Plan|]. split; [exact Ctx|].
        change (body (lo_place lo (fn x)) (context x) s
          (SelectPhi.after_moves st v (SelectPhi.moves_for pm (context x) (eb_label eb) (b_phis b))) y).
        rewrite Home. exact (SelectPhi.phi_body pm _ _ _ _ (eb_label eb) (b_phis b) _ Body Change Sim).
Qed.

(** A terminator may follow source locations that emit no instructions.
    We skip those locations before recovering the tested word. *)
Lemma plain_run ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> plain x = true ->
  reaches mode c pc u -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry (X & Fn & Listed & Match) Ok Machine First.
  pose proof First as (_ & _ & _ & _ & _ & (Doom & Objects & Neg & _) & _ & Replay & _ & _ & _ & _ & inner & Anchor & Frame).
  unfold plain in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => rename j into term end.
  unfold matches in Match. rewrite Act in Match. destruct l as [[func st locals doom pt] cs m fuel].
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at lc_fuel] in Fn,Match,Doom,Objects,Neg.
  subst func doom. destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & At & Aligned & Prefix & Empty & Point).
  injection Point as -> -> ->. pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
  unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
  assert (Same : b_jump b = term).
  { destruct (b_jump b),term; try contradiction; cbn [Abi.lower_jump] in J;
      repeat match type of J with context [match ?q with _ => _ end] => destruct q end; congruence. }
  rewrite Same,Name in First,Frame,Replay |- *.
  set (xs := flat_map SelectLayout.source post ++ residual b (pre ++ post)) in *.
  assert (Erased : prepared_insts xs = []).
  { apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
    unfold xs,prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { destruct (terminator _ _ _ _ _ Listed _ _ _ _ B At Aligned) as (_ & Place & _).
    unfold jump_pc,group_lines,jump_lines in Place. rewrite length_app, <- Body,Name in Place.
    cbn [List.length] in Place. rewrite Nat.add_succ_r in Place. unfold start,emitted. rewrite Act. exact Place. }
  pose proof (here _ _ _ _ _ _ _ _ Frame) as State.
  destruct term as [t|src t f| | | |]; try discriminate.
  { rewrite !andb_true_iff in Ok. destruct Ok as [[Fall Direct] Nil].
    destruct (redge_moves _ _ _ _) eqn:Moves in Nil; [|discriminate].
    pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs t m fuel Erased) as Local.
    destruct (arm _ _ _ x eb t "j" (start os x) (start os x) None _ _ _ _ Entry X Listed Direct First State
      ltac:(intros; lia) ltac:(intros; discriminate)) as (dst & Label & Land).
    assert (Pending : SelectLocalPrefix.declarations xs = []) by (rewrite SelectLocalJump.prepared,Erased;reflexivity).
    specialize (Land st locals cs m fuel u Neg Objects Local eq_refl eq_refl Pending State).
    rewrite Moves in Land. destruct Land as [_ [End _]].
    { split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap Cell _; now exists h|].
      split; [reflexivity|]. split; [reflexivity|intros p Away; reflexivity]. }
    pose proof (SelectEdges.fallthrough _ _ _ _ _ Listed n b eb (pre ++ post) t Unique At Aligned Fall) as Edge.
    unfold jump_pc,group_lines,jump_lines in Edge. rewrite length_app, <- Body,Name,Jump in Edge.
    cbn [List.length] in Edge. rewrite Nat.add_succ_r in Edge.
    unfold rejump_lines,rpjump_lines,rselected_edge in Edge. fold (following (lowered x) n) in Edge.
    rewrite Fall,Moves,Nat.add_0_r in Edge. destruct Edge as [Line Target].
    unfold edge_name in Label. rewrite Label in Target. injection Target as Eq. subst dst.
    unfold start in Machine |- *. rewrite Act in Machine |- *.
    destruct (End eq_refl (reach_label mode c _ u _ Machine Line)) as (next & Path & Run).
    eapply routed_label; [exact Line|eapply rt_trans; [exact (local_run _ _ _ _ _ Local)|exact Path]|exact Run]. }
  rewrite !andb_true_iff in Ok. destruct Ok as [[[Input Yes] No] Plain].
  destruct Anchor as (pl & base & resume & _ & _ & _ & _ & Return & _ & _ & Loan & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)).
  pose proof (ProviderRoot.below _ _ Root) as Low. destruct Root as (_ & (_ & _ & _ & _ & _ & Lim & _) & _).
  assert (Bound : within (PacketTransfer.physical c) (call_machine inner)) by (split; [apply Z.lt_le_incl;exact Low|exact Lim]).
  pose proof (local_locations ge lo [] (fn x) st locals cs (eb_label eb) xs [] (JBranch src t f) m fuel Erased) as Local.
  rewrite app_nil_r in Local.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Local) as Test.
  destruct (integer_at md x (call_machine inner) st locals cs (eb_label eb) [] (JBranch src t f) m fuel u true src X Input
    (fun v k off InT Home => free_slot w md os a _ _ _ _ _ _ _ _ X Frame eq_refl InT (or_introl (eq_sym Home)))
    ltac:(intros v ->; now left) State (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Test))) as [value Word].
  destruct (test_prefix md (PacketTransfer.physical c) (call_machine inner) a ge lo (context x) (fn x) st locals cs (eb_label eb) xs t f m fuel u src value
    Local Word Bound State) as (Steps & Nonempty & Trace).
  set (prefix := test_lines (context x) src) in *.
  assert (Code : emitted x = prefix ++ rselected_branch (context x) Ne t f (eb_label eb) (following (lowered x) n)).
  { unfold emitted. rewrite Act,Jump. destruct src; reflexivity. }
  destruct (SelectFused.branch_window os md x n eb b (pre ++ post) prefix Ne "ne" t f Built Unique X Listed Act At Aligned Plain Code
    Nonempty eq_refl) as (Open & Inside & Fall).
  destruct (arm _ _ _ x eb t "t" _ _ _ _ _ _ _ Entry X Listed Yes First State Inside (Fall t)) as (jt & T & TrueArm).
  destruct (arm _ _ _ x eb f "f" _ _ _ _ _ _ _ Entry X Listed No First State Inside (Fall f)) as (jf & F & FalseArm).
  rewrite Code in Here. destruct (SelectRoutes.placed_split _ _ _ _ Here) as [PrefixAt Branch].
  assert (LocalTest : stays_on mode prefix).
  { unfold prefix,test_lines. destruct src; try destruct (nm_find _ _);
      try (apply SelectLetRoute.append_stays; [apply SelectLetRoute.load_stays|]);
      intros line [<-|[]] v; apply ordinary_here; discriminate. }
  assert (Pending : SelectLocalPrefix.declarations xs = []) by (rewrite SelectLocalJump.prepared,Erased;reflexivity).
  eapply RootRoutes.finish_trace_by; [exact LocalTest|exact Nonempty|exact Trace|exact PrefixAt|exact Open|].
  intros v (Flag & Bytes & Active & Effect) Advance.
  eexists. split; [exact (local_run _ _ _ _ _ Steps)|].
  eapply RootRoutes.route_by with (cc:=Ne) (suffix:="ne"); [exact (Advance Machine)|exact Unique|reflexivity|exact Branch|exact T|exact F| |];
    cbn [condition_holds SelectCompare.test_for]; rewrite Flag;
    destruct (wrap S32 value =? 0); try discriminate; intro.
  - exact (TrueArm st locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending Active Effect).
  - exact (FalseArm st locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending Active Effect).
Qed.

(** The IR saves the comparison result in a temporary. The processor
    keeps only the flags, so the temporary must have a ghost home.
    Both arms inherit their capabilities from the store before the test. *)
Lemma branch ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> accepts x = true ->
  reaches mode c pc u -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry Site Ok Machine First. apply orb_true_iff in Ok as [Plain|Test].
  { exact (plain_run _ _ _ _ _ _ _ Entry Site Plain Machine First). }
  pose proof Site as (X & Fn & Listed & _). apply andb_true_iff in Test as [Family Edges].
  destruct (fused_form _ Family) as (n & eb & cc & half & q & y & t & f & Act & Jump & Check).
  rewrite Act,Jump in Edges. apply andb_true_iff in Edges as [Yes No].
  unfold fused_ok in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[[Hidden A] B] _] _] Calls].
  destruct (SelectFused.fused_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Jump Site Hidden)
    as (b & gs & d & xs & -> & At & Aligned & Here & Point & Prepared & Ghost & Member).
  pose proof First as (_ & _ & _ & _ & _ & (Doom & Objects & Neg & _) & _ & Replay & _ & _ & _ & _ & inner & Anchor & Frame).
  destruct l as [[func st locals doom pt] cs m fuel].
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at lc_fuel] in Fn,Point,Doom,Objects,Neg.
  subst func doom pt.
  set (cur := at_inst (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f) m fuel) in *.
  pose proof (here _ _ _ _ _ _ _ _ Frame) as State.
  destruct (item_facts _ _ X) as (Index & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  set (k := SelectCompare.int_class half) in *.
  set (i := Let d W (Cmp cc k) [q;y]).
  destruct (SelectFused.skip_prefix ge lo (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f)
    m fuel d W _ _ (or_introl eq_refl) Prepared) as (locs & Empty & Skip).
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Skip) as Test.
  pose proof (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Test)) as Reads.
  set (s := call_machine inner) in *.
  assert (Input : forall arg, In arg [q;y] -> integer_source x k arg = true ->
    exists z, input_word half (context x) s u (view (lo_place lo (fn x)) st) arg z).
  { intros arg Use Arg. exact (integer_at md x s st locals cs (eb_label eb) (i::locs) (JBranch (Tmp d) t f) m fuel u half arg X Arg
      (fun v kind off InT Home => free_slot w md os a _ _ _ _ _ _ _ _ X Frame eq_refl InT (or_introl (eq_sym Home)))
      ltac:(intros v Eq; apply Amd64EmitFusion.value_names; now rewrite <- Eq) State Reads). }
  destruct (Input q (or_introl eq_refl) A) as [vx Left].
  destruct (Input y (or_intror (or_introl eq_refl)) B) as [vy Right].
  set (prefix := rcompare_flags (context x) k q y).
  pose proof (SelectPair.compare_nonempty (context x) half q y) as Nonempty.
  assert (Code : emitted x = prefix ++ rselected_branch (context x) cc t f (eb_label eb) (following (lowered x) n))
    by (unfold emitted; now rewrite Act,Jump).
  destruct (SelectFused.branch_window os md x n eb b gs prefix cc suffix t f Built Unique X Listed Act At Aligned Calls Code
    Nonempty Cond) as (Open & Inside & Fall).
  destruct (arm _ _ _ x eb t "t" _ _ _ _ _ _ _ Entry X Listed Yes First State Inside (Fall t)) as (jt & T & TrueArm).
  destruct (arm _ _ _ x eb f "f" _ _ _ _ _ _ _ Entry X Listed No First State Inside (Fall f)) as (jf & F & FalseArm).
  destruct State as (pl & ctx & P & C & Body).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some ctx) in C. rewrite Ctx in C. injection C as <-.
  rewrite Code in Here. rewrite <- Pm in Member,Ghost.
  assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
    (rewrite Pm; exact (valid_function_temps _ _ (proj1 Program) (nth_error_In _ _ Index))).
  destruct Anchor as (pl & base & resume & _ & _ & _ & _ & Return & _ & _ & Loan & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj (proj1 Return) (conj (proj1 (proj2 Return)) Loan)).
  pose proof (ProviderRoot.below _ _ Root) as Low. destruct Root as (_ & (_ & _ & _ & _ & _ & Lim & _) & _).
  assert (Bounds : within (PacketTransfer.physical c) s) by (split; [apply Z.lt_le_incl;exact Low|exact Lim]).
  pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
  destruct (SelectPair.branch_input _ (PacketTransfer.physical c) _ (lc_mem cur) _ _ _ _ _ Bounds BP Left) as (lhs & P1 & Safe1 & V1).
  destruct (SelectPair.branch_input _ (PacketTransfer.physical c) _ (lc_mem cur) _ _ _ _ _ Bounds BP Right) as (r & P2 & Safe2 & V2).
  pose proof (SelectFlags.flags_trace a (PacketTransfer.physical c) lo cur (context x) half cc suffix q y lhs r u Cond P1 P2 Safe1 Safe2) as Trace.
  rewrite V1,V2 in Trace.
  eapply (RootCompare.compare_run_by md c a mode ge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ half cc suffix q y u _ _ _ jt jf cur prefix
    (SelectLetRoute.compare_stays mode _ _ _ _) Machine Skip Unique Empty Cond (input_value _ _ _ ge _ _ _ half Left) (input_value _ _ _ ge _ _ _ half Right)
    Nonempty Trace Names Member Ghost Body Here Open T F).
  intros take last v target Steps New Keep Bytes Map.
  assert (Pending : pending_locals cur = []).
  { change (SelectLocalPrefix.declarations xs = []). now rewrite SelectLocalJump.prepared,Prepared. }
  destruct take; [apply (TrueArm last locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending)|
    apply (FalseArm last locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending)].
  all: try (exists (lowered x),(context x); exact (conj Plan (conj Ctx New))).
  all: split; [reflexivity|]; split; [reflexivity|]; split; [exact Keep|]; split; [exact Map|split; [reflexivity|intros p Away; congruence]].
Qed.
End Branch.
