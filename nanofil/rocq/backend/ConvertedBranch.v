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
  RootCompare SelectPair SelectFlags EmitOps RemotePoll RemoteSnapshot RemoteBranch BufferedBase BufferedAdvance
  RootPollWindow SelectPollStep SelectPhi SelectConstPhi SelectEdgeState ProviderLoan SelectPollRun SelectRun
  BufferedPhiMoves RootPhi FixedSender RootJump.
From Backend Require Import ConvertedEdge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition plain x := match action x with
  | Terminator n eb => match eb_jump eb with
    | EJumpPlain (PJump (JGoto (Poll dst))) => SelectPollStep.accepts_edge x (eb_label eb) dst "j" && SelectFused.runtime_only x
    | EJumpPlain (PJump (JGoto (To dst))) => match redge_moves (context x) (eb_label eb) (To dst) "j" with
        | [] => direct x eb (To dst) "j"
        | _ => match find_block dst (fn_blocks (fn x)) with
          | Some target => SelectConstPhi.goto_edge x (eb_label eb) dst target
          | None => false end end
    | EJumpPlain (PJump (JBranch src t f)) => integer_source x W src && RemoteBranch.direct x eb t "t" &&
        RemoteBranch.direct x eb f "f" && SelectFused.runtime_only x
    | _ => false end
  | _ => false end.

Definition fused x := fam_fused x && match action x with
  | Terminator _ eb => match eb_jump eb with
    | EJumpCmp _ _ _ _ t f => RemoteBranch.direct x eb t "t" && RemoteBranch.direct x eb f "f"
    | _ => false end
  | _ => false end.

Definition accepts x := plain x || fused x || SelectPair.fam_pair RemoteBranch.direct x.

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
Hypothesis Outside : returns_outside a c /\ BufferedBase.support w md os a mode c.

(** A terminator starts at a fresh cut. The prologue and the pending
    result move cannot be the source of this edge. *)
Lemma source_frame ro words rc x l pc u n eb :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> action x = Terminator n eb ->
  ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  exists root s, frame_ready l /\ active_frame w md os a root s l u /\ within (PacketTransfer.physical c) s /\
    RemoteReplay.replay LinkedIR.E_boundary md ge c ys l /\
    ConvertedCut.anchor w md os a c ys root u /\ ConvertedInvoke.direct md c root l u /\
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
    + split; [exact Replay|]. split; [exact Anchor|]. split; [exact Direct|].
      destruct (item_facts _ _ X) as (At & _). apply nth_error_In in At. rewrite <- Fn in At.
      exact (ConvertedScalar.advance E w md os a mode ge c ys call _ _ _ _ l pc u root s
        (SelectRuntime.linked_origins _ _ Honest) Program Entry Child Anchor Direct State At
        (fun b => proj2 (proj2 (proj2 Control)) b None)).
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [-> _]. now elim (fresh_cut _ _ Built _ X).
Qed.

Let route := ConvertedEdge.arm E w md os a mode ge c ys call K initial Built Unique Program.

(** The child can stop for collection while its caller waits. The
    collector preserves the bytes above the child, including the
    converted arguments and the return address of the adapter. *)
Lemma poll ro words ctx x inner s curr pc u p tag dst st locals cs m fuel v start source :
  let f := fn x in let rc := context x in let entry := enter_at f st locals cs p (Poll dst) m fuel in
  MissEntry.entry w md c K ro call ys words ctx -> In x (items md) -> listing os (index x) f (lowered x) rc ->
  SelectPollStep.accepts_edge x p dst tag = true -> pending_locals curr = [] ->
  ConvertedInvoke.nested E w md os a ge c ys c curr pc u -> ConvertedCut.anchor w md os a c ys inner u ->
  ConvertedInvoke.direct md c inner curr u -> active_frame w md os a inner s curr u ->
  (forall b, lf_at (lc_frame curr) <> Enter b None) -> fuel < 0 -> (local_objects f = [] -> locals = []) ->
  local_path ge lo [] curr entry -> bytes v = bytes u -> locals = lf_locals (lc_frame curr) ->
  active md s entry v -> private_effect s curr u entry v -> reaches mode c start v ->
  lc_mem source = m -> lreachable ge lo source entry ->
  (forall j d, slot (rc_cx rc) KThread = Some d -> label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    RootPollWindow.interval_by (OutsideStep:=E) (result:=result) os md a ge mode rc p tag dst j c initial start) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false source start v.
Proof.
  intros f rc entry Entry X Listed Check Pending (_ & NE & Actual & Types & Account & Bank & Map & Roots & Alive & _)
    Anchor Direct Frame Before Neg Objects Jump Bytes Same Mid Effect Machine Equal Path Window.
  pose proof (proj1 (proj1 Entry)) as Parent.
  pose proof Effect as (Mem & CS & _ & Mapped & Fn & _).
  pose proof (RootJump.local_live w md os a c inner s curr u entry v Frame Alive Before ltac:(discriminate)
    Mem CS Fn Same ltac:(now rewrite Pending) (unchanged_words _ _ _ _ Bytes) Mid) as AtEntry.
  change (f = lf_fn (lc_frame curr)) in Fn. change (cs = lc_callers curr) in CS. change (m = lc_mem curr) in Mem.
  destruct (ConvertedChild.setup w md os a c ys call _ _ _ _ _ _ Entry Anchor) as [Setup _].
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.private_root _ _ _ _ Setup) as (Low & _ & TLS & Limit & Top & _).
  pose proof (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  destruct (item_facts _ _ X) as (At & _). apply nth_error_In in At. fold f in At. rewrite Fn in At.
  destruct (BufferedAdvance.edge_roots_body w md os a ge c inner s curr u entry v entry
    (SelectRuntime.linked_origins _ _ Honest) (BufferedAccess.preserve _ _ _ Ready) Program
    (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Types)) Apart
    (conj Low (conj TLS (conj Limit Top))) Roots Alive Frame At Before Mid
    (conj Effect (ex_intro _ [] (conj Jump (fixed_slots _ _ _ _ _ _ Bytes)))) Mid Effect ltac:(discriminate)
    Same (unchanged_words _ _ _ _ Bytes) (fun _ _ H => H)) as [State Held].
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual Jump) as Run.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Types Jump) as Replay.
  refine (RemotePoll.scan E w md os a mode ge c ys call K Built Unique Honest Program initial ro words ctx x inner s p tag dst
    st locals cs m fuel v start source Entry Outside X Listed Check AtEntry Neg Setup _ Replay State Held Machine Equal Path Window _).
  - unfold FixedSender.backed. now rewrite Mapped.
  - intros b j z last rest out Site Begin Written Strip Back Keep Resume Resident Live.
    assert (Control : frame_ready out).
    { split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate]. }
    right. left. split; [exact Site|]. split; [reflexivity|]. split; [change (cs <> []); now rewrite CS|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Run Written) Strip)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Written) Strip)|].
    cbn [out at_inst lc_mem lc_callers lc_frame lf_locals]. split; [now rewrite Mem|].
    split; [unfold balance in *; now rewrite Same,CS,Mem|]. split; [exact Back|]. split; [exact Resident|].
    split; [exact Live|]. split; [exact Begin|]. exists inner. split.
    + pose proof (proj1 (bounds_at _ _ _ _ _ _ _ _ Frame)) as Height.
      eapply ConvertedChild.keep; [exact Anchor|]. intros q Range. rewrite Keep by lia. now rewrite Bytes.
    + split; [apply running; [exact Control|now exists s|exact Begin]|].
      unfold ConvertedInvoke.direct in *. rewrite (ConvertedScalar.level md _ _ _ (here _ _ _ _ _ _ _ _ Resume) ltac:(discriminate)).
      rewrite (ConvertedScalar.level md _ _ _ (here _ _ _ _ _ _ _ _ Frame) Before) in Direct.
      cbn [out at_inst lc_frame lc_callers lf_fn]. fold f. now rewrite CS,Fn.
Qed.

Lemma arm ro words rc x eb t tag base stop next inner s curr pc u :
  MissEntry.entry w md c K ro call ys words rc -> In x (items md) ->
  listing os (index x) (fn x) (lowered x) (context x) -> RemoteBranch.direct x eb t tag = true ->
  (forall b, find_block (edge_label t) (fn_blocks (fn x)) = Some b -> SelectLocalPrefix.declarations (b_insts b) = []) ->
  ConvertedInvoke.nested E w md os a ge c ys c curr pc u -> ConvertedCut.anchor w md os a c ys inner u ->
  ConvertedInvoke.direct md c inner curr u -> active_frame w md os a inner s curr u ->
  (forall b, lf_at (lc_frame curr) <> Enter b None) ->
  (forall l j y, (exists i, site os md i l j) -> item_start os md j -> frame_ready l ->
    active md s l y -> private_step ge lo s curr u l y -> initial c l j y) ->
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
  intros Entry X Listed Ok Clear First Anchor Direct Frame Before Finish Inside Fall.
  destruct t as [dst|dst].
  2: { change (SelectPollStep.accepts_edge x (eb_label eb) dst tag = true) in Ok.
       destruct (find_block dst (fn_blocks (fn x))) as [target|] eqn:Found.
       2: { unfold SelectPollStep.accepts_edge in Ok. rewrite Found in Ok. discriminate. }
       destruct (SelectPhi.target_site os md Unique x dst target X Listed Found) as (j & _ & _ & Label & _).
       exists j. split; [exact Label|]. intros st locals cs m fuel v mid Neg Objects Local Bytes Same Pending Mid Eff.
       assert (Positive : (0 < List.length (redge_moves (context x) (eb_label eb) (Poll dst) tag))%nat).
       { rewrite RootPollWindow.poll_lines. unfold rpollcheck. rewrite !length_app. cbn [List.length app]. lia. }
       split; [exact Label|]. split; [intro Nil; rewrite Nil in Positive; now elim (Nat.lt_irrefl 0%nat)|].
       intros k skip Start Taken Here Range Machine. exists mid. split; [apply rt_refl|].
       rewrite (Inside k ltac:(destruct skip; lia)).
       refine (poll ro words rc x inner s curr pc u
         (eb_label eb) tag dst st locals cs m fuel v k mid Entry X Listed Ok Pending First Anchor Direct Frame Before Neg Objects
         Local Bytes Same Mid Eff Machine eq_refl (rt_refl _ _ _) _).
       intros q d Slot Target. exact (RootPollWindow.arm_window_by os md a ge mode Unique (context x) (eb_label eb) tag dst
         q d c initial base stop k skip Slot Target Inside (Nat.lt_le_incl _ _ Start) (fun E => Fall _ Target (Taken E)) Here Range). }
  pose proof First as (_ & _ & _ & Replay & _).
  exact (route _ _ _ x eb (To dst) tag base stop next s curr u Entry X Listed Ok Clear Replay Finish Inside Fall).
Qed.

(** A terminator may follow source locations that emit no instructions.
    We skip those locations before recovering the tested word. *)
Lemma plain_run ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> plain x = true ->
  reaches mode c pc u -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry Site Ok Machine First.
  unfold plain in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (source_frame _ _ _ _ _ _ _ _ _ Entry Site Act First)
    as (inner & s & (Doom & Objects & Neg & _) & Frame & Bound & Replay & Anchor & Gap & Finish).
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
  rewrite Same,Name in First,Gap,Finish,Frame,Replay |- *.
  set (xs := flat_map SelectLayout.source post ++ residual b (pre ++ post)) in *.
  pose proof First as (_ & _ & _ & _ & _ & _ & _ & _ & Live & _).
  pose proof (successors Program Entry Replay Live) as Clear.
  assert (Erased : prepared_insts xs = []).
  { apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
    unfold xs,prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
  assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
  { destruct (terminator _ _ _ _ _ Listed _ _ _ _ B At Aligned) as (_ & Place & _).
    unfold jump_pc,group_lines,jump_lines in Place. rewrite length_app, <- Body,Name in Place.
    cbn [List.length] in Place. rewrite Nat.add_succ_r in Place. unfold start,emitted. rewrite Act. exact Place. }
  pose proof (here _ _ _ _ _ _ _ _ Frame) as State.
  destruct term as [t|src t f| | | |]; try discriminate.
  { destruct t as [dst|dst].
    2: { apply andb_true_iff in Ok as [Check Calls].
         pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs (Poll dst) m fuel Erased) as Local.
         set (source := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (Poll dst)) m fuel).
         assert (Pending : pending_locals source = []).
         { change (SelectLocalPrefix.declarations xs = []). now rewrite SelectLocalJump.prepared,Erased. }
         refine (poll ro words rc x inner s source _ u
           (eb_label eb) "j" dst st locals cs m fuel u (start os x) source
           Entry X Listed Check Pending First Anchor Gap Frame ltac:(discriminate) Neg Objects
           Local eq_refl eq_refl State _ Machine eq_refl (local_run _ _ _ _ _ Local) _).
         - split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap Cell _; now exists h|].
           split; [reflexivity|]. split; [reflexivity|intros p Away; reflexivity].
         - intros j d. exact (RootPollWindow.poll_window_by os md a ge mode Unique Built x n eb b (pre ++ post) dst j d c initial
             X Listed Act Jump At Aligned Here Calls). }
    destruct (redge_moves _ _ _ _) eqn:Schedule in Ok.
    2: {
      destruct (find_block _ _) as [target|] eqn:Found; [|discriminate].
      unfold SelectConstPhi.goto_edge in Ok. apply andb_true_iff in Ok as [Moves Lines].
      assert (Nonempty : emitted x <> []) by (destruct (emitted x);discriminate).
      assert (No : resumes os md x = []) by (apply SelectFused.no_returns; destruct (emitted x); [contradiction|exact Lines]).
      destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
        as (j & locs & rest & Label & [Boundary Begin] & Insts & Skip & Next).
      set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (To dst)) m fuel).
      pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs (To dst) m fuel Erased) as Local.
      pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Replay Local) as Entered.
      pose proof (fun d k pairs arg => RemotePoll.incoming E w md os a mode ge c ys call K Built Program
        _ _ _ _ _ _ _ _ _ _ _ _ d k pairs arg Entry Entered Found) as Read.
      pose proof (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as Path.
      destruct (BufferedPhiMoves.edge_moves_by w md os rt a ge c inner s x st locals cs (eb_label eb) dst m fuel target u
        (Exec (eb_label eb) xs (JGoto (To dst))) _ curr Program X Found Read Path Local Frame Bound Moves) as (done & Trace & End).
      refine (ProviderLoan.transfer a mode E result ge lo c (cuts os md) initial (cuts os md) (fun _ H => H) false curr _ u _).
      refine (SelectPhi.edge_prefix_by os md Unique a ge (ProviderLoan.restricted a mode) Built x n eb b (pre ++ post) dst j _ curr u _ done
        X Listed Act Jump At Aligned Here No Nonempty
        (SelectPair.run_trace_by a _ ge lo (cuts os md) _ _ curr (start os x) u _ _
          (SelectPollRun.edge_stays os a (ProviderLoan.restricted a mode) _ _ _ _) Trace) Label _).
      intros v Done. destruct (End v Done) as (last & e & New & Map & Bytes & Keep & Flow & Phis & Writes & Words).
      destruct (item_facts _ _ X) as (Fn & _ & Plan & Ctx & _). apply nth_error_In in Fn.
      assert (Place : lo_place lo (fn x) = allocated_placement (fn x) (lowered x) (context x)).
      { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
      rewrite <- Place in Phis,Writes,New,Words.
      pose proof (SelectEdgeState.enter_written md ge (fn x) st locals cs (eb_label eb) dst m fuel target last last e
        Neg Found Phis Writes (loses_same _ _)) as Step.
      set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
      assert (Steps : local_path ge lo (pointers (b_phis target)) curr out).
      { eapply rt_trans; [exact (local_prefix _ _ _ _ _ Local)|].
        eapply rt_trans; [exact (RootPhi.written md ge _ _ _ _ _ _ _ _ _ _ (proj1 Program) Fn Found Step)|].
        apply local_prefix. rewrite Insts. now apply local_locations. }
      exists out. split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply as_tree,SelectRun.leaf.
      unfold ProviderLoan.next. rewrite Boundary. apply as_tree,SelectRun.leaf.
      refine (Finish out j v (Next _ _ _ _ _) Begin _ _ _).
      - split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
      - now exists (lowered x),(context x).
      - split; [exact (conj eq_refl (conj eq_refl (conj Keep (conj Map (conj eq_refl Bytes)))))|].
        exists (pointers (b_phis target)). split; [exact Steps|]. split; [|exact Flow].
        split; [reflexivity|]. split; [|exact Words].
        change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations xs).
        rewrite (SelectLocalJump.prepared xs),Erased. change (SelectLocalPrefix.declarations rest = []).
        rewrite <- (skip_declarations locs rest Skip),<- Insts.
        exact (Clear (To dst) (or_introl eq_refl) target Found). }
    set (t := To dst) in *. rename dst into label0. rename Schedule into Moves. rename Ok into Direct.
    pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs t m fuel Erased) as Local.
    destruct (route _ _ _ x eb t "j" (start os x) (start os x) None s _ _ Entry X Listed Direct (Clear t (or_introl eq_refl)) Replay Finish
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
  destruct (arm _ _ _ x eb t "t" _ _ _ inner s _ _ _ Entry X Listed Yes (Clear t (or_introl eq_refl)) First Anchor Gap Frame ltac:(discriminate) Finish Inside (Fall t)) as (jt & T & TrueArm).
  destruct (arm _ _ _ x eb f "f" _ _ _ inner s _ _ _ Entry X Listed No (Clear f (or_intror (or_introl eq_refl))) First Anchor Gap Frame ltac:(discriminate) Finish Inside (Fall f)) as (jf & F & FalseArm).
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

(** The child computes a word in RAX before testing it. We replay
    the first binding to recover the comparison operands, then use
    the child's stack bounds on both paths to the next cut. *)
Lemma pair_run ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> SelectPair.fam_pair RemoteBranch.direct x = true ->
  reaches mode c pc u -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry Site Ok Machine First. pose proof Site as (X & Fn & Listed & _).
  destruct (SelectPair.pair_form _ _ Ok) as (n & eb & q & k & o & args & cc & half & y & t & f & Act & Jump & Check).
  unfold SelectPair.accepts_pair in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[Hidden Pair] Yes] No] Calls].
  destruct (SelectFused.hidden_site os md x l pc n eb t f (placement_of x)
    (fun d => [Let q k o args; Let d W (Cmp cc (SelectCompare.int_class half)) [Tmp q;y]]) Act
    (fun b gs A => SelectPair.pair_suffix _ _ _ _ _ _ _ _ _ _ _ _ _ A Jump) Site Hidden)
    as (b & gs & d & xs & -> & At & Aligned & Here & Point & Prepared & Ghost & Member).
  destruct (source_frame _ _ _ _ _ _ _ _ _ Entry Site Act First)
    as (inner & s & (Doom & Objects & Neg & _) & Frame & Bounds & Replay & Anchor & Gap & Finish).
  destruct l as [[func st locals doom pt] cs m fuel].
  cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at lc_fuel] in Fn,Point,Doom,Objects,Neg.
  subst func doom pt.
  set (cur := at_inst (fn x) st locals cs (eb_label eb) xs (JBranch (Tmp d) t f) m fuel) in *.
  destruct (item_facts _ _ X) as (Index & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  destruct (SelectPair.pair_window os md x n eb b gs q k o args cc half y t f suffix
    Built Unique X Listed Act At Aligned Calls Jump Cond) as (Code & Open & Inside & Fall).
  pose proof First as (_ & _ & _ & _ & _ & _ & _ & _ & Live & _).
  pose proof (successors Program Entry Replay Live) as Clear.
  destruct (arm _ _ _ x eb t "t" _ _ _ inner s _ _ _ Entry X Listed Yes (Clear t (or_introl eq_refl)) First Anchor Gap Frame ltac:(discriminate) Finish Inside (Fall t)) as (jt & T & TrueArm).
  destruct (arm _ _ _ x eb f "f" _ _ _ inner s _ _ _ Entry X Listed No (Clear f (or_intror (or_introl eq_refl))) First Anchor Gap Frame ltac:(discriminate) Finish Inside (Fall f)) as (jf & F & FalseArm).
  destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & ctx & P & C & Body).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some ctx) in C. rewrite Ctx in C. injection C as <-.
  rewrite Code in Here. fold (placement_of x) in Pair. rewrite <- Pm in Member,Ghost,Pair.
  assert (Names : NoDup (map fst (pm_temps (lo_place lo (fn x))))) by
    (rewrite Pm; exact (valid_function_temps _ _ (proj1 Program) (nth_error_In _ _ Index))).
  assert (Reads : forall next, lreachable ge lo cur next -> located_operands lo next).
  { intros next Steps. exact (proj1 (ConvertedLive.typed_after _ _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay Steps)). }
  assert (Free : SelectLet.free_slots (lo_place lo (fn x)) (context x) s u).
  { rewrite Pm. intros v kind off InT Home.
    exact (free_slot w md os a _ _ _ _ _ _ _ _ X Frame eq_refl InT (or_introl (eq_sym Home))). }
  assert (Compare : stays_on mode (rcompare_with_reg (context x) half (reg_name "a" half) y)).
  { unfold rcompare_with_reg. destruct (direct_src_operand _ _ _);
      [|apply SelectLetRoute.append_stays; [apply SelectLetRoute.load_stays|]];
      intros line [<-|[]] v; apply ordinary_here; discriminate. }
  eapply (RootCompare.checked_route_by md c a mode ge _ _ _ (context x) s (fn x) st locals cs (eb_label eb) xs d t f m fuel
    half cc suffix q y u _ jt jf k o args (SelectLetRoute.int_stays mode _ _ _ _ _ _ _) Compare Machine Pair Unique Prepared Cond Names Member Ghost Body
    Bounds Free Reads Here Open T F).
  intros take last v target Steps New Keep Bytes Map.
  assert (Pending : pending_locals cur = []).
  { change (SelectLocalPrefix.declarations xs = []). now rewrite SelectLocalJump.prepared,Prepared. }
  destruct take; [apply (TrueArm last locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending)|
    apply (FalseArm last locals cs m fuel v Neg Objects Steps Bytes eq_refl Pending)].
  all: try (exists (lowered x),(context x); exact (conj Plan (conj Ctx New))).
  all: split; [reflexivity|]; split; [reflexivity|]; split; [exact Keep|]; split; [exact Map|split; [reflexivity|intros p Away; congruence]].
Qed.

(** The IR saves the comparison result in a temporary. The processor
    keeps only the flags, so the temporary must have a ghost home.
    Both arms inherit their capabilities from the store before the test. *)
Lemma branch ro words rc x l pc u :
  MissEntry.entry w md c K ro call ys words rc -> site os md x l pc -> accepts x = true ->
  reaches mode c pc u -> ConvertedInvoke.nested E w md os a ge c ys c l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false l pc u.
Proof.
  intros Entry Site Ok Machine First. apply orb_true_iff in Ok as [Ok|Pair].
  2: exact (pair_run _ _ _ _ _ _ _ Entry Site Pair Machine First).
  apply orb_true_iff in Ok as [Plain|Test].
  { exact (plain_run _ _ _ _ _ _ _ Entry Site Plain Machine First). }
  pose proof Site as (X & Fn & Listed & _). apply andb_true_iff in Test as [Family Edges].
  destruct (fused_form _ Family) as (n & eb & cc & half & q & y & t & f & Act & Jump & Check).
  rewrite Act,Jump in Edges. apply andb_true_iff in Edges as [Yes No].
  unfold fused_ok in Check. destruct (EmitOps.cond_code cc) as [suffix|] eqn:Cond; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[[[[Hidden A] B] _] _] Calls].
  destruct (SelectFused.fused_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Jump Site Hidden)
    as (b & gs & d & xs & -> & At & Aligned & Here & Point & Prepared & Ghost & Member).
  destruct (source_frame _ _ _ _ _ _ _ _ _ Entry Site Act First)
    as (inner & s & (Doom & Objects & Neg & _) & Frame & Bounds & Replay & Anchor & Gap & Finish).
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
  pose proof First as (_ & _ & _ & _ & _ & _ & _ & _ & Live & _).
  pose proof (successors Program Entry Replay Live) as Clear.
  destruct (arm _ _ _ x eb t "t" _ _ _ inner s _ _ _ Entry X Listed Yes (Clear t (or_introl eq_refl)) First Anchor Gap Frame ltac:(discriminate) Finish Inside (Fall t)) as (jt & T & TrueArm).
  destruct (arm _ _ _ x eb f "f" _ _ _ inner s _ _ _ Entry X Listed No (Clear f (or_intror (or_introl eq_refl))) First Anchor Gap Frame ltac:(discriminate) Finish Inside (Fall f)) as (jf & F & FalseArm).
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
