(** A [[phi]] schedule reads the old homes before it writes the new
    ones. The destination can lie anywhere in the file. We recover
    the public execution and the private frame at its first instruction. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Walk.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64ProcedureLoop Amd64Labels Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectEdges SelectFragment
  SelectCopy SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectFamilies SelectRouting
  SelectTerms SelectPhiBindings.
From Backend Require RootEntry RootJump SelectLocalJump SelectLocalPrefix OpenLocated SelectPhi
  SelectRuntime SelectRun SelectGoto SelectPair SelectConstPhi SelectFused SelectPollRun SelectEdgeState
  ProviderLoan Ledger BufferedOrigin BufferEntry BufferedBase BufferedAdvance BufferedFrame FixedSender
  FixedAnchor FixedPublic BufferedPhiInput RootPhi BufferedJump BufferedPhiMoves.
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

(** The same argument works for register shuffles and for schedules
    that copy a pointer's lower word to a new slot. *)
Lemma finish root s l pc u j next v results : now_at root l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) -> active_frame w md os a root s l u ->
  In (IFunc (lf_fn (lc_frame l))) md -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  active md s next v -> private_effect s l u next v -> local_path ge lo results l next ->
  slot_flow lo s l u (lf_store (lc_frame next)) v results ->
  frame_ready next -> lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (SelectLocalPrefix.once (lf_fn (lc_frame l)) = true -> pending_locals next = pending_locals l) ->
  untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v -> item_start os md j ->
  (exists y, site os md y next j) -> rep c next j v.
Proof.
  intros Now Open Account State At First New Eff Steps Flow Frame Same Pending Words Begin Site.
  destruct (BufferedAdvance.edge_roots w md os a ge (FixedAnchor.tail w md os a how) how c root Test sites s l pc u next v next
    (SelectRuntime.linked_origins _ _ Honest) Now State At First New (conj Eff (ex_intro _ results (conj Steps Flow)))
    New Eff Frame Same Words (fun _ _ h => h)) as [After Roots].
  destruct Now as [Ready Outside Origin Program Path Replay Back Anchor _ _ _ Alive Bank].
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready) as G.
  pose proof (proj1 G) as Member.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Steps Path Replay Open) as (Later & Again & Arrived).
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (_ & Saved).
  destruct Eff as (Mem & CS & _ & Map & Fn & Bytes).
  split; [reflexivity|]. split; [exact Site|]. left. exists root. split; [|split; [exact Arrived|now rewrite Mem]].
  constructor; try assumption.
  - unfold FixedSender.backed. now rewrite Map.
  - exact (Saved v Bytes).
  - auto.
  - left. split; [exact Begin|]. apply running; [exact Frame|now exists s|exact Begin].
  - eapply RootJump.local_live; [exact State|exact Alive|exact First|exact (fun b => proj2 (proj2 (proj2 Frame)) b None)|
      exact Mem|exact CS|exact Fn|exact Same|exact Pending|exact Words|exact New].
  - unfold balance in *. now rewrite Same,Mem,CS.
Qed.

(** A register shuffle leaves every stack word unchanged. Its outgoing
    pointer demands therefore use the original slots. *)
Theorem row : forall x l pc u inner, site os md x l pc ->
  fam_phi x = true -> now_at inner l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (BufferedBase.result effect w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how effect ge route c) c false l pc u.
Proof.
  intros x l pc u root Site Ok Inv Open Account. pose proof Site as (X & _ & Listed & _).
  unfold fam_phi in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[dst|]| | | | |] end; try discriminate.
  destruct (find_block _ _) as [target|] eqn:Found; [|discriminate].
  apply andb_true_iff in Ok as [Ok Lines]. apply andb_true_iff in Ok as [Complete Check].
  destruct (plain_facts md os a x Lines) as (Nonempty & No & _).
  destruct (BufferedJump.jump_start w md os a ge route how c Built x root l pc u n eb (JGoto (To dst)) Act Jump I Site Inv)
    as (s & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Objects & State & Empty & E & Aligned & Here).
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary Begin] & Insts & Skip & Next).
  pose proof Inv as [Ready _ _ Program Path _ _ _ _ _ _ _ _]. pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready) as G.
  pose proof (proj1 G) as Member.
  set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (To dst)) m fuel).
  set (entry := enter_at (fn x) st locals cs (eb_label eb) (To dst) m fuel).
  assert (Local : local_path ge lo [] curr entry) by now apply goto_local.
  destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Member Path Local) as (At & _).
  refine (ProviderLoan.transfer a route effect _ ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false curr _ u _).
  refine (SelectPhi.edge_run_by os md Unique a ge (ProviderLoan.restricted a route) Built x n eb b gs dst _ j _ curr u _
    X Listed Act Jump E Aligned Here No Nonempty Check Label _).
  intros v Same Sim. unfold SelectGoto.checked_moves in Check. apply andb_true_iff in Check as [Check _].
  apply andb_true_iff in Check as [Independent _].
  destruct (BufferedPhiInput.phi_enter md ge c s x st locals cs (eb_label eb) dst m fuel target u v Valid Plain Reads Env
    G X Neg Found Complete Independent At (here _ _ _ _ _ _ _ _ State) Same Sim) as [Enter New].
  set (last := SelectPhi.after_moves st u (SelectPhi.moves_for (placement_of x) (context x) (eb_label eb) (b_phis target))).
  set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
  assert (Steps : local_path ge lo [] curr out).
  { eapply rt_trans; [exact Local|]. eapply rt_trans; [exact Enter|]. rewrite Insts. now apply local_locations. }
  assert (Eff : private_effect s curr u out v).
  { split; [reflexivity|]. split; [reflexivity|]. split.
    - change (inherits st last). intros h cap Cell _. exists h. unfold last,SelectPhi.after_moves in Cell.
      destruct h; try assumption. destruct (RegsProof.find_pmove_dst _ _) as [mv|]; [destruct (pmv_half mv); discriminate|assumption].
    - destruct Same as (Bytes & M & _). split; [exact M|]. split; [reflexivity|]. intros addr Away. now rewrite Bytes. }
  exists out. split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply as_tree,SelectRun.leaf.
  unfold ProviderLoan.next. rewrite Boundary. apply as_tree,SelectRun.leaf.
  destruct (item_facts _ _ X) as (Fn & _). apply nth_error_In in Fn.
  refine (finish root s curr (start os x) u j out v [] Inv Open Account State Fn ltac:(discriminate) New Eff Steps
    (fixed_slots _ _ _ _ _ _ (proj1 Same)) _ eq_refl _ (unchanged_words _ _ _ _ (proj1 Same)) Begin (Next _ _ _ _ _)).
  - split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
  - intro Once. pose proof (RootJump.target md ge c _ _ _ _ _ _ _ _ _ (To dst) Program Member Path (or_introl eq_refl) Once target Found) as Clear.
    rewrite Insts,(skip_declarations _ _ Skip) in Clear.
    change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations xs).
    now rewrite Clear,SelectLocalJump.prepared,Empty.
Qed.

(** The processor runs the move schedule before it jumps. The private
    loan covers those moves and ends at the destination's first cut. *)
Theorem scheduled : forall x l pc u inner, site os md x l pc ->
  SelectConstPhi.fam_goto_phi x = true -> now_at inner l pc u -> OpenLocated.open_reached effect md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (BufferedBase.result effect w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how effect ge route c) c false l pc u.
Proof.
  intros x l pc u root Site Ok Inv Open Account. pose proof Site as (X & _ & Listed & _).
  unfold SelectConstPhi.fam_goto_phi in Ok. destruct (action x) as [| | |n eb|] eqn:Act; try discriminate.
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [[dst|]| | | | |] end; try discriminate.
  destruct (find_block _ _) as [target|] eqn:Found; [|discriminate].
  destruct (b_phis target) eqn:Ps; [discriminate|]. unfold SelectConstPhi.goto_edge in Ok. apply andb_true_iff in Ok as [Moves Lines].
  assert (Nonempty : emitted x <> []) by (destruct (emitted x);discriminate).
  assert (No : resumes os md x = []) by (apply SelectFused.no_returns; destruct (emitted x); [contradiction|exact Lines]).
  destruct (BufferedJump.jump_start w md os a ge route how c Built x root l pc u n eb (JGoto (To dst)) Act Jump I Site Inv)
    as (s & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Objects & State & Empty & E & Aligned & Here).
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary Begin] & Insts & Skip & Next).
  pose proof Inv as [Ready _ _ Program Path _ _ Anchor _ _ _ _ _].
  pose proof (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready) as G.
  pose proof (proj1 G) as Member.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (Bound & _).
  set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto (To dst)) m fuel).
  pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs (To dst) m fuel Empty) as Local.
  destruct (BufferedPhiMoves.edge_moves w md os rt a ge c root s x st locals cs (eb_label eb) dst m fuel target u
    (Exec (eb_label eb) xs (JGoto (To dst))) _ Program G X Found Path Local State Bound Moves) as (post & Trace & End).
  refine (ProviderLoan.transfer a route effect _ ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false curr _ u _).
  refine (SelectPhi.edge_prefix_by os md Unique a ge (ProviderLoan.restricted a route) Built x n eb b gs dst j _ curr u _ post
    X Listed Act Jump E Aligned Here No Nonempty
    (SelectPair.run_trace_by a _ ge lo (cuts os md) _ _ curr (start os x) u _ _
      (SelectPollRun.edge_stays os a (ProviderLoan.restricted a route) _ _ _ _) Trace) Label _).
  intros v Done. destruct (End v Done) as (last & e & Frame & Map & Bytes & Keep & Flow & Phis & Writes & Words).
  destruct (item_facts _ _ X) as (Fn & _ & Plan & Ctx & _). apply nth_error_In in Fn.
  assert (Place : lo_place lo (fn x) = allocated_placement (fn x) (lowered x) (context x)).
  { unfold lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Place in Phis,Writes,Frame,Words.
  pose proof (SelectEdgeState.enter_written md ge (fn x) st locals cs (eb_label eb) dst m fuel target last last e
    Neg Found Phis Writes (loses_same _ _)) as Step.
  set (out := at_inst (fn x) last locals cs dst rest (b_jump target) m (fuel-1)).
  assert (Steps : local_path ge lo (pointers (b_phis target)) curr out).
  { eapply rt_trans; [exact (local_prefix _ _ _ _ _ Local)|].
    eapply rt_trans; [exact (RootPhi.written md ge _ _ _ _ _ _ _ _ _ _ (proj1 Program) Fn Found Step)|].
    apply local_prefix. rewrite Insts. now apply local_locations. }
  exists out. split; [exact (local_run _ _ _ _ _ Steps)|]. rewrite Boundary. apply as_tree,SelectRun.leaf.
  unfold ProviderLoan.next. rewrite Boundary. apply as_tree,SelectRun.leaf.
  refine (finish root s curr (start os x) u j out v _ Inv Open Account State Fn ltac:(discriminate) _ _ Steps Flow
    _ eq_refl _ Words Begin (Next _ _ _ _ _)).
  - exists (lowered x),(context x). exact (conj Plan (conj Ctx Frame)).
  - exact (conj eq_refl (conj eq_refl (conj Keep (conj Map (conj eq_refl Bytes))))).
  - split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate].
  - intro Once. pose proof (RootJump.target md ge c _ _ _ _ _ _ _ _ _ (To dst) Program Member Path (or_introl eq_refl) Once target Found) as Clear.
    rewrite Insts,(skip_declarations _ _ Skip) in Clear.
    change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations xs).
    now rewrite Clear,SelectLocalJump.prepared,Empty.
Qed.
End Edges.
