(** A child can branch while its caller waits for a result. Both
    arms use the child's stack for operands and keep the caller's
    saved packet above the active [[frame]]. *)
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
  BufferedAccess ConvertedChild ConvertedInvoke ConvertedScalar LinkedIR
  RootCompare SelectPair SelectFlags EmitOps.
From Backend Require Import ConvertedEdge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition plain x := match action x with
  | Terminator n eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto t)) => direct x eb t "j" &&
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

Section Branch.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site) (K : SelectFootprint.tracked).
Let lo := layout_of md.
Let initial := ConvertedChild.combined E w md os a mode ge c ys call.
Let result := ConvertedDelivery.returned E w ge call.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Program : program_ok md ge.

(** A terminator starts at a fresh cut. The prologue and the pending
    result move cannot be the source of this edge. *)
Lemma source_frame ro words rc x l pc u n eb :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> action x = Terminator n eb ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  exists root s, frame_ready l /\ active_frame w md os a root s l u /\ within (PacketTransfer.physical c) s /\
    RemoteReplay.replay LinkedIR.E_boundary md ge c ys l /\
    forall next j v, (exists i, site os md i next j) -> item_start os md j -> frame_ready next ->
      active md s next v -> private_step ge lo s l u next v -> initial c next j v.
Proof.
  intros Entry (X & Fn & _ & Match) Act Child. unfold matches in Match. rewrite Act in Match.
  pose proof Child as (_ & _ & _ & Replay & _ & _ & _ & _ & _ & _ & root & Anchor & Phase & Direct).
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s State] _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - exists root,s. split; [exact Control|]. split; [exact State|]. split.
    + destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
      pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (Low & _ & _ & Limit & _).
      destruct (bounds_at _ _ _ _ _ _ _ _ State) as [Height Lim].
      change (stack s <= stack (call_machine c) /\ limit s = limit (call_machine c)). lia.
    + split; [exact Replay|]. destruct (item_facts _ _ X) as (At & _). apply nth_error_In in At. rewrite <- Fn in At.
      exact (ConvertedScalar.advance E w md os a mode ge c ys call _ _ _ _ l pc u root s
        (SelectRuntime.linked_origins _ _ Honest) Program Entry Child Anchor Direct State At
        (fun b => proj2 (proj2 (proj2 Control)) b None)).
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [-> _]. now elim (fresh_cut _ _ Built _ X).
Qed.

Let route := ConvertedEdge.arm E w md os a mode ge c ys call K initial Built Unique Program.

(** A terminator may follow source locations that emit no instructions.
    We skip those locations before recovering the tested word. *)
Lemma plain_run ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> plain x = true ->
  local_objects (fn x) = [] -> reaches mode c pc u -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry Site Ok NoneHere Machine First.
  unfold plain in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (source_frame _ _ _ _ _ _ _ _ _ Entry Site Act First)
    as (inner & s & (Doom & Objects & Neg & _) & Frame & Bound & Replay & Finish).
  destruct Site as (X & Fn & Listed & Match).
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
  rewrite Same,Name in Finish,Frame,Replay |- *.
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
  { apply andb_true_iff in Ok as [Direct Nil].
    destruct (redge_moves _ _ _ _) eqn:Moves in Nil; [|discriminate].
    pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs t m fuel Erased) as Local.
    destruct (route _ _ _ x eb t "j" (start os x) (start os x) None s _ _ Entry X Listed Direct NoneHere Replay Finish
      ltac:(intros; lia) ltac:(intros; discriminate)) as (dst & Label & Land).
    assert (Pending : SelectLocalPrefix.declarations xs = []) by (rewrite SelectLocalJump.prepared,Erased;reflexivity).
    specialize (Land st locals cs m fuel u Neg Objects Local eq_refl eq_refl Pending State).
    rewrite Moves in Land. destruct Land as [_ [End _]].
    { split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap Cell _; now exists h|].
      split; [reflexivity|]. split; [reflexivity|intros p Away; reflexivity]. }
    destruct (to_next t (following (lowered x) n)) eqn:Fall.
    2: { unfold emitted in Here. rewrite Act,Jump in Here. unfold rejump_lines,rpjump_lines,rselected_edge,redge in Here.
      rewrite Fall,Moves in Here. pose proof (Here O _ eq_refl) as Line. rewrite Nat.add_0_r in Line.
      eapply routed_line; [exact Line|apply ordinary_here; discriminate| |].
      - exists (Basic (Amd64AuditDecode.Jump None (edge_name (context x) t))). split; [reflexivity|].
        intros p size need Touch. rewrite file_attempted_basic in Touch. discriminate.
      - intro h. assert (Go : file_step a h (start os x) (ins0 "jmp" [sym (edge_name (context x) t)]) u = Some (Go dst,u)).
        { change (option_map (fun j => (Go j,u)) (label_pc (output_lines os) (edge_name (context x) t)) = Some (Go dst,u)). now rewrite Label. }
        destruct (End eq_refl (reach_step mode c _ u _ _ _ h dst u Machine Line (ordinary_here mode "jmp" _ _ u ltac:(discriminate)) Go))
          as (next & Path & Run).
        unfold edge_name,ins0 in Go. rewrite Go. exists next. split; [eapply rt_trans; [exact (local_run _ _ _ _ _ Local)|exact Path]|exact Run]. }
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
  pose proof (local_locations ge lo [] (fn x) st locals cs (eb_label eb) xs [] (JBranch src t f) m fuel Erased) as Local.
  rewrite app_nil_r in Local.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Local) as Test.
  destruct (integer_at md x s st locals cs (eb_label eb) [] (JBranch src t f) m fuel u true src X Input
    (fun v k off InT Home => free_slot w md os a _ _ _ _ _ _ _ _ X Frame eq_refl InT (or_introl (eq_sym Home)))
    ltac:(intros v ->; now left) State (proj1 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Test))) as [value Word].
  destruct (test_prefix md (PacketTransfer.physical c) s a ge lo (context x) (fn x) st locals cs (eb_label eb) xs t f m fuel u src value
    Local Word Bound State) as (Steps & Nonempty & Trace).
  set (prefix := test_lines (context x) src) in *.
  assert (Code : emitted x = prefix ++ rselected_branch (context x) Ne t f (eb_label eb) (following (lowered x) n)).
  { unfold emitted. rewrite Act,Jump. destruct src; reflexivity. }
  destruct (SelectFused.branch_window os md x n eb b (pre ++ post) prefix Ne "ne" t f Built Unique X Listed Act At Aligned Plain Code
    Nonempty eq_refl) as (Open & Inside & Fall).
  destruct (route _ _ _ x eb t "t" _ _ _ s _ _ Entry X Listed Yes NoneHere Replay Finish Inside (Fall t)) as (jt & T & TrueArm).
  destruct (route _ _ _ x eb f "f" _ _ _ s _ _ Entry X Listed No NoneHere Replay Finish Inside (Fall f)) as (jf & F & FalseArm).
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
  local_objects (fn x) = [] -> reaches mode c pc u -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry Site Ok NoneHere Machine First. apply orb_true_iff in Ok as [Plain|Test].
  { exact (plain_run _ _ _ _ _ _ _ Entry Site Plain NoneHere Machine First). }
  pose proof Site as (X & Fn & Listed & _). apply andb_true_iff in Test as [Family Edges].
  destruct (fused_form _ Family) as (n & eb & cc & half & q & y & t & f & Act & Jump & Check).
  rewrite Act,Jump in Edges. apply andb_true_iff in Edges as [Yes No].
  unfold fused_ok in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[[Hidden A] B] _] _] Calls].
  destruct (SelectFused.fused_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Jump Site Hidden)
    as (b & gs & d & xs & -> & At & Aligned & Here & Point & Prepared & Ghost & Member).
  destruct (source_frame _ _ _ _ _ _ _ _ _ Entry Site Act First)
    as (inner & s & (Doom & Objects & Neg & _) & Frame & Bounds & Replay & Finish).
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
  destruct (route _ _ _ x eb t "t" _ _ _ s _ _ Entry X Listed Yes NoneHere Replay Finish Inside (Fall t)) as (jt & T & TrueArm).
  destruct (route _ _ _ x eb f "f" _ _ _ s _ _ Entry X Listed No NoneHere Replay Finish Inside (Fall f)) as (jf & F & FalseArm).
  destruct State as (pl & ctx & P & C & Body).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some ctx) in C. rewrite Ctx in C. injection C as <-.
  rewrite Code in Here. rewrite <- Pm in Member,Ghost.
  assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
    (rewrite Pm; exact (valid_function_temps _ _ (proj1 Program) (nth_error_In _ _ Index))).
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
