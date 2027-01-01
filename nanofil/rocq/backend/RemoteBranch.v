(** A converted variadic function tests a word in its private [[frame]].
    Both jumps must reach a block that needs no assignments or poll.
    The public packet follows the same branch as the machine. *)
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
  ProviderRoot SelectRun SelectPhi.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition direct x eb t tag :=
  match find_block (edge_label t) (fn_blocks (fn x)), redge_moves (context x) (eb_label eb) t tag with
  | Some b, [] => match b_phis b with [] => true | _ => false end
  | _,_ => false end.

Definition accepts x := match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpPlain (PJump (JBranch src t f)) => integer_source x W src && direct x eb t "t" &&
        direct x eb f "f" && SelectFused.runtime_only x
    | _ => false end
  | _ => false end.

(** The caller can describe the same private frame with different entry
    states. Its base pointer fixes the address of every stack slot, and
    its untouched bytes still hold all the saved registers. *)
Lemma same_frame md s t l u v : active md s l u -> active md t l u -> active md s l v ->
  bytes v = bytes u -> active md t l v.
Proof.
  intros (p & r & P & R & B) (q & k & Q & K & C) (z & h & Z & H & D) Bytes.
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
    lf_store (lc_frame mid) = lf_store (lc_frame curr) ->
    active md s mid v -> private_effect s curr u mid v ->
    RootRoutes.arm_by (OutsideStep:=E) (result:=result) a mode ge lo (cuts os md) initial c mid base stop v
      (redge_moves (context x) (eb_label eb) t tag) (edge_name (context x) t) j (to_next t next).
Proof.
  intros Entry X Listed Ok First State Inside Fall. unfold direct in Ok.
  destruct (find_block _ _) as [b|] eqn:Found; [|discriminate]. destruct (redge_moves _ _ _ _); [|discriminate].
  destruct (b_phis b) eqn:Phis; [|discriminate].
  destruct (SelectPhi.target_site os md Unique x _ b X Listed Found) as (j & locs & rest & Label & [Cut Begin] & Insts & Empty & Site).
  exists j. split; [exact Label|]. intros st locals cs m fuel v mid Neg Objects Local Bytes Same Pending Equal Mid Eff.
  eapply RootRoutes.scheduled_arm_by with (post:=fun y => y = v); [exact Label|exact Inside|apply Fall; exact Label|auto| |].
  - intros k _ _ End. rewrite Nat.add_0_r in End. now apply End.
  - intros y ->.
    set (start := at_inst (fn x) st locals cs (edge_label t) (locs ++ rest) (b_jump b) m (fuel-1)).
    set (out := at_inst (fn x) st locals cs (edge_label t) rest (b_jump b) m (fuel-1)).
    assert (Step : local_path ge lo [] mid start).
    { apply rt_step. split.
      2: { split; [reflexivity|]. split; [reflexivity|]. cbn [mid enter_at lc_frame lf_fn lf_at point_defs]. rewrite Found,Phis. tauto. }
      eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
        (c':=mkConfig (Semantics.mkFrame (fn x) (view (lo_place lo (fn x)) st) locals None (Exec (edge_label t) (locs ++ rest) (b_jump b))) (callers_of lo cs) m (fuel-1));
        try apply loses_same; try reflexivity.
      - apply step_next. cbn -[find_block view phis_env lo_place]. rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found.
        cbn -[view phis_env lo_place]. now rewrite Phis,Insts.
      - cbn -[find_block view]. rewrite Found,Phis. apply writes_same. }
    assert (Land : local_path ge lo [] mid out) by (eapply rt_trans; [exact Step|now apply local_locations]).
    exists out. split; [exact (local_run _ _ _ _ _ Land)|]. rewrite Cut. apply as_tree,SelectRun.leaf. left.
    refine (ConvertedLive.advance E w md os a ge c ys curr pc u out j v _ _ _ _ _ Program
      (SelectRuntime.linked_origins _ _ Honest) Entry First (Site _ _ _ _ _) Begin _ _).
    + split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
    + intros inner _ Frame. destruct Eff as (Mem & CS & Store & Map & Fn & _).
      split.
      * change (active md (call_machine inner) mid v). unfold active. rewrite Fn.
        rewrite Equal. apply (same_frame md s _ curr u v State (here _ _ _ _ _ _ _ _ Frame)); [|exact Bytes].
        unfold active in Mid. now rewrite Fn,Equal in Mid.
      * split; [split; [exact Mem|]; split; [exact CS|]; split; [exact Store|]; split; [exact Map|]; split; [exact Fn|intros p _;now rewrite Bytes]|].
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
        now rewrite No in H.
Qed.

(** A terminator may follow source locations that emit no instructions.
    We skip those locations before recovering the tested word. *)
Lemma branch ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> accepts x = true ->
  reaches mode c pc u -> ConvertedCut.first E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry (X & Fn & Listed & Match) Ok Machine First.
  pose proof First as (_ & _ & _ & _ & _ & (Doom & Objects & Neg & _) & _ & Replay & _ & _ & _ & _ & inner & Anchor & Frame).
  unfold accepts in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [|src t f| | | |] end; try discriminate.
  rewrite !andb_true_iff in Ok. destruct Ok as [[[Input Yes] No] Plain].
  unfold matches in Match. rewrite Act in Match. destruct l as [[func st locals doom pt] cs m fuel].
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at lc_fuel] in Fn,Match,Doom,Objects,Neg.
  subst func doom. destruct pt as [|name [pred|]|]; try contradiction.
  destruct Match as (-> & b & pre & post & B & At & Aligned & Prefix & Empty & Point).
  injection Point as -> -> ->. pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
  unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
  assert (Same : b_jump b = JBranch src t f).
  { destruct (b_jump b); try contradiction; cbn [Abi.lower_jump] in J;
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
  - exact (TrueArm st locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending eq_refl Active Effect).
  - exact (FalseArm st locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending eq_refl Active Effect).
Qed.
End Branch.
