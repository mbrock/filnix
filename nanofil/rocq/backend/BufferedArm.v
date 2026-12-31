(** The machine can run a comparison and several [[phi]] moves before
    it reaches a label. The IR enters the chosen block between these
    operations. We recover the collector's roots at that point so the
    arm can also take a slow [[poll]]. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Walk.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64ProcedureLoop Amd64Labels Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectEdges SelectFragment
  SelectCopy SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectFamilies SelectRouting
  SelectTerms SelectPhiBindings.
From Backend Require Import Amd64Step Amd64Asm Amd64Procedure Amd64LoopGuard Amd64AuditDecode Amd64Survives.
From Backend Require RootEntry RootJump SelectLocalJump OpenLocated SelectPhi SelectRuntime SelectRun
  SelectGoto SelectPollRun SelectEdgeState Ledger RootPhi RootRoutes RootPollWindow SelectPollStep
  BufferedOrigin BufferedBase BufferedAdvance BufferedFrame FixedSender FixedAnchor FixedPublic BufferedPhiInput BufferedJump
  BufferedPhiMoves BufferedPollCompose.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Edges.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (how : BufferedOrigin.binding) (c : function_call).
Let lo := layout_of md.
Let sites := BufferedBase.support w md os a route.
Let now_at := BufferedBase.current w md os a how ge sites [] c.
Let rep := BufferedBase.either w md os a how effect ge route c.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Test : BufferedOrigin.buffered c = true.
Let SlowPoll := BufferedPollCompose.run effect w md os a ge route how.
Let result := BufferedBase.checked effect w ge.

(** At the target label the public execution has consumed both the
    branch and the assignments. A poll can instead stop in the runtime. *)
Lemma checked x eb t tag base stop next root s curr pc u :
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) -> checked_edge x eb t tag = true ->
  now_at root curr pc u -> OpenLocated.open_reached effect md ge c curr -> Ledger.account w (call_memory c) (lc_mem curr) ->
  active_frame w md os a root s curr u -> (forall j, (base < j < stop)%nat -> cuts os md j = false) ->
  (forall j, label_pc (output_lines os) (edge_name (context x) t) = Some j -> to_next t next = true ->
    cuts os md stop = false /\ nth_error (output_lines os) stop = Some (label (edge_name (context x) t)) /\ j = S stop) ->
  exists j, label_pc (output_lines os) (edge_name (context x) t) = Some j /\
    forall st locals cs m fuel v, let entry := enter_at (fn x) st locals cs (eb_label eb) t m fuel in
    fuel < 0 -> (local_objects (fn x) = [] -> locals = []) -> local_path ge lo [] curr entry ->
    bytes v = bytes u -> (forall b, lf_at (lc_frame curr) <> Enter b None) ->
    locals = lf_locals (lc_frame curr) -> pending_locals curr = [] -> SelectLocalJump.clear (fn x) (edge_label t) ->
    active md s entry v -> private_effect s curr u entry v ->
    RootRoutes.arm_by (OutsideStep:=effect) (result:=result) a route ge lo (cuts os md) rep c entry base stop v
      (redge_moves (context x) (eb_label eb) t tag) (edge_name (context x) t) j (to_next t next).
Proof.
  intros X Listed Ok Inv Open Account State Inside Fall.
  destruct (find_block (edge_label t) (fn_blocks (fn x))) as [target|] eqn:Found.
  2: { unfold checked_edge,simple_edge in Ok. rewrite Found in Ok. destruct t; cbn [edge_label] in Found;
       try unfold SelectPollStep.accepts_edge in Ok; rewrite Found in Ok; discriminate. }
  destruct (SelectPhi.target_site os md Unique x _ target X Listed Found)
    as (j & locs & rest & Label & [Boundary Begin] & Insts & Skip & Next).
  exists j. split; [exact Label|]. intros st locals cs m fuel v entry Neg Objects Local Bytes First Same Pending Clear Mid Eff.
  apply orb_true_iff in Ok as [Simple|Moves].
  { destruct (BufferedJump.landing effect w md os a ge route how c Unique Honest Test x eb t tag root s curr pc u st locals cs m fuel v
      X Listed Simple Inv Open State Neg Objects Local Bytes First Same Pending Clear Mid Eff)
      as (Empty & dst & out & D & Cut & Site & Steps & Mem & After & Reach).
    change (label_pc (output_lines os) (edge_name (context x) t) = Some j) in Label. rewrite Label in D. injection D as <-.
    rewrite Empty. eapply RootRoutes.scheduled_arm_by with (post:=fun y => y = v); [exact Label|exact Inside|apply Fall; exact Label|auto| |].
    - intros k _ _ End. rewrite Nat.add_0_r in End. now apply End.
    - intros y ->. exists out. split; [exact Steps|]. rewrite Boundary. apply as_tree,SelectRun.leaf.
      split; [reflexivity|]. split; [exact Site|]. left. exists root. split; [exact After|]. split; [exact Reach|now rewrite Mem]. }
  pose proof Inv as [Ready Outside Origin Program Path Replay Back Anchor _ _ _ Alive Bank].
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready) as G.
  pose proof (proj1 G) as Member.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Local Path Replay Open) as (Reach & Again & More).
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  pose proof Eff as (Mem & CS & _ & Map & Fn & Private).
  destruct (BufferedAdvance.edge_roots_enter w md os a ge (FixedAnchor.tail w md os a how) how c root Test sites s curr pc u entry v entry
    (SelectRuntime.linked_origins _ _ Honest) Inv State ltac:(rewrite <- Fn; exact At) First Mid
    (conj Eff (ex_intro _ [] (conj Local (fixed_slots _ _ _ _ _ _ Bytes)))) Mid Eff ltac:(discriminate) Same
    (unchanged_words _ _ _ _ Bytes) (fun _ _ h => h)) as [AtEntry Live].
  pose proof (RootJump.local_live w md os a c root s curr u entry v State Alive First ltac:(discriminate) Mem CS Fn Same
    ltac:(now rewrite Pending) (unchanged_words _ _ _ _ Bytes) Mid) as EntryLive.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (Bound & Saved).
  specialize (Saved v Private). unfold FixedSender.backed in Back. rewrite <- Map in Back.
  unfold balance in Bank. rewrite <- Same,<- CS,<- Mem in Bank. rewrite <- Mem in Account.
  destruct t as [dst|dst]; cbn [edge_label] in Found,Label,Insts,Next,Clear.
  2: { assert (Positive : (0 < List.length (redge_moves (context x) (eb_label eb) (Poll dst) tag))%nat).
       { rewrite RootPollWindow.poll_lines. unfold rpollcheck. rewrite !length_app. cbn [List.length app]. lia. }
       split; [exact Label|]. split; [intro Nil; rewrite Nil in Positive; now elim (Nat.lt_irrefl 0%nat)|].
       intros k skip Start Taken Here Range Machine. exists entry. split; [apply rt_refl|].
       rewrite (Inside k ltac:(destruct skip; lia)).
       refine (SlowPoll x c root s v k (eb_label eb) tag dst st locals cs (Enter dst (Some (eb_label eb))) m fuel rep Test
         Bank Program Honest Built Unique X Listed Moves _ (fun which => origin_address md os a Built x which X)
         Neg Objects ltac:(discriminate) (rt_refl _ _ _) Ready Outside Origin Reach Again Machine Back Saved AtEntry Live EntryLive
         eq_refl Clear More Account _).
       - intros dstpc d Slot Target. exact (RootPollWindow.arm_window_by os md a ge route Unique (context x) (eb_label eb) tag dst
           dstpc d c rep base stop k skip Slot Target Inside (Nat.lt_le_incl _ _ Start) (fun E => Fall _ Target (Taken E)) Here Range).
       - intros out q y Site New Arrived Paid. split; [reflexivity|]. split; [exact Site|]. left. now exists root. }
  set (out := fun last => at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
  assert (Finish : forall last y results, active md s (out last) y -> private_effect s entry v (out last) y ->
    local_path ge lo results entry (out last) -> slot_flow lo s entry v last y results ->
    untouched_words (lo_place lo (fn x)) s v y -> rep c (out last) j y).
  { intros last y results New Effect Steps Flow Words.
    destruct (BufferedAdvance.edge_roots_from w md os a ge (FixedAnchor.tail w md os a how) how c root Test s entry v (out last) y (out last)
      (SelectRuntime.linked_origins _ _ Honest) Ready Program Reach Saved Live EntryLive AtEntry At ltac:(discriminate)
      New (conj Effect (ex_intro _ results (conj Steps Flow))) New Effect ltac:(discriminate) eq_refl Words (fun _ _ h => h))
      as [After Roots].
    destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Steps Reach Again More) as (Later & Redo & Arrived).
    destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Saved (bounds_at _ _ _ _ _ _ _ _ AtEntry)) as (_ & Save).
    destruct Effect as (_ & _ & _ & Map' & _ & Keep).
    split; [reflexivity|]. split; [apply Next|]. left. exists root. split; [|now split].
    assert (Frame : frame_ready (out last)).
    { split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate]. }
    constructor; try assumption.
    - unfold FixedSender.backed. now rewrite Map'.
    - exact (Save y Keep).
    - auto.
    - left. split; [exact Begin|]. apply running; [exact Frame|now exists s|exact Begin].
    - eapply RootJump.local_live; [exact AtEntry|exact EntryLive|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |exact Words|exact New].
      intro Once. specialize (Clear Once target Found). now rewrite Insts,(skip_declarations _ _ Skip) in Clear. }
  rewrite Found in Moves. apply orb_true_iff in Moves as [Moves|Literal].
  - apply andb_true_iff in Moves as [Complete Check].
    eapply RootRoutes.move_arm_by; [exact Label|exact Check|exact Inside|apply Fall; exact Label|].
    intros y Unchanged Sim. unfold SelectGoto.checked_moves in Check. apply andb_true_iff in Check as [Check _].
    apply andb_true_iff in Check as [Independent _].
    destruct (BufferedPhiInput.phi_enter md ge c s x st locals cs (eb_label eb) dst m fuel target v y Valid Plain Reads Env
      G X Neg Found Complete Independent Reach Mid Unchanged Sim) as [Enter New].
    set (last := SelectPhi.after_moves st v (SelectPhi.moves_for (placement_of x) (context x) (eb_label eb) (b_phis target))).
    assert (Steps : local_path ge lo [] entry (out last)).
    { eapply rt_trans; [exact Enter|]. rewrite Insts. now apply local_locations. }
    exists (out last). split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply as_tree,SelectRun.leaf.
    refine (Finish last y [] New _ Steps (fixed_slots _ _ _ _ _ _ (proj1 Unchanged)) (unchanged_words _ _ _ _ (proj1 Unchanged))).
    split; [reflexivity|]. split; [reflexivity|]. split.
    + change (inherits st last). intros h cap Cell _. exists h. unfold last,SelectPhi.after_moves in Cell.
      destruct h; try assumption. destruct (RegsProof.find_pmove_dst _ _) as [mv|]; [destruct (pmv_half mv); discriminate|assumption].
    + destruct Unchanged as (B & M & _). split; [exact M|]. split; [reflexivity|]. intros addr Away. now rewrite B.
  - destruct (BufferedPhiMoves.edge_moves w md os rt a ge c root s x st locals cs (eb_label eb) dst m fuel target v
      (Enter dst (Some (eb_label eb))) _ Program G X Found Reach (rt_refl _ _ _) AtEntry Bound Literal) as (post & Trace & End).
    eapply RootRoutes.scheduled_arm_by with (post:=post); [exact Label|exact Inside|apply Fall; exact Label| | |].
    + intro Nil. rewrite Nil in Trace. exact Trace.
    + intros k Here Interior. eapply RootRoutes.run_trace_by; [apply SelectPollRun.edge_stays|exact Trace|exact Here|exact Interior].
    + intros y Done. destruct (End y Done) as (last & e & Frame & Mapped & LocalBytes & Keep & Flow & Phis & Writes & Words).
      assert (Place : lo_place lo (fn x) = allocated_placement (fn x) (lowered x) (context x)).
      { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
      rewrite <- Place in Phis,Writes,Frame,Words.
      pose proof (SelectEdgeState.enter_written md ge (fn x) st locals cs (eb_label eb) dst m fuel target last last e
        Neg Found Phis Writes (loses_same _ _)) as Step.
      assert (Steps : local_path ge lo (pointers (b_phis target)) entry (out last)).
      { eapply rt_trans; [exact (RootPhi.written _ _ _ _ _ _ _ _ _ _ _ _ Valid At Found Step)|].
        apply local_prefix. rewrite Insts. now apply local_locations. }
      exists (out last). split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply as_tree,SelectRun.leaf.
      refine (Finish last y _ _ _ Steps Flow Words).
      * exists (lowered x),(context x). exact (conj Plan (conj Ctx Frame)).
      * exact (conj eq_refl (conj eq_refl (conj Keep (conj Mapped (conj eq_refl LocalBytes))))).
Qed.
End Edges.
