(** A jump may skip several blocks or fall through to the next label.
    In both cases we follow the public IR through the destination's
    [[phi]] assignments while the private frame keeps its stack slots. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectFamilies SelectIdentity SelectRouting SelectTerms.
From Backend Require RootCut RootEntry RootPhiInput RootAdvance SelectLocalJump SelectLocalPrefix OpenLocated AdapterCases
  SelectPhi SelectPollDemand SelectForwardWindow SelectLocalKeep SelectRuntime RootPaths SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Jump.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (c : function_call).
Let lo := layout_of md.
Let sites := RootKind.support w md os a route.
Let now_at := RootCut.current w md os a ge true sites [] c.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Test : PacketRoot.adapter c = true.

(** A terminator starts outside the result moves of any pending call. *)
Lemma jump_start x root l pc u n eb j : action x = Terminator n eb -> eb_jump eb = EJumpPlain (PJump j) ->
  (match j with JGoto _ | JBranch _ _ _ => True | _ => False end) ->
  site os md x l pc -> now_at root l pc u ->
  exists s0 st locals cs xs m fuel b gs, pc = start os x /\
    l = at_inst (fn x) st locals cs (eb_label eb) xs j m fuel /\
    fuel < 0 /\ (local_objects (fn x) = [] -> locals = []) /\
    active_frame w md os a root s0 l u /\ prepared_insts xs = [] /\
    nth_error (allocated_blocks (lowered x)) n = Some eb /\ aligned (lowered x) b eb gs /\
    placed_at (output_lines os) pc (emitted x).
Proof.
  intros Act Jump Kind (X & Fn & List & Match) [_ _ _ _ _ _ _ _ _ [[_ Phase]|[Suffix _]] _ _ _];
    unfold matches in Match; rewrite Act in Match.
  2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
       destruct Match as [-> _]. now elim (fresh_cut _ _ Built _ X). }
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Locals & Neg & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->. pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    assert (Same : b_jump b = j).
    { destruct (b_jump b),j; try contradiction; cbn [Abi.lower_jump] in J;
        repeat match type of J with context [match ?q with _ => _ end] => destruct q end; congruence. }
    exists s0,st,locals,cs,(flat_map source post ++ residual b (pre ++ post)),m,fuel,b,(pre ++ post).
    split; [reflexivity|]. split; [now rewrite Same,Name|]. split; [exact Neg|]. split; [exact Locals|]. split; [exact CurrentFrame|].
    split.
    + apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
      unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity.
    + split; [exact E|]. split; [exact Aligned|].
      destruct (terminator _ _ _ _ _ List _ _ _ _ B E Aligned) as (_ & Here & _).
      unfold jump_pc,group_lines,jump_lines in Here. rewrite length_app, <- Body,Name in Here.
      cbn [List.length] in Here. rewrite Nat.add_succ_r in Here. unfold start,emitted. rewrite Act. exact Here.
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. destruct Match as [-> _]. now elim (fresh_cut _ _ Built _ X).
Qed.

(** The allocator tracks which block the public execution reached.
    The destination cannot restart the function's local declarations. *)
Lemma target f st locals cs b ins j m fuel t : program_ok md ge -> In (IFunc (call_function c)) md ->
  reached md ge c (at_inst f st locals cs b ins j m fuel) -> In t (jump_targets j) -> SelectLocalJump.clear f (edge_label t).
Proof.
  intros (V & P & R & G) Member Path Edge.
  destruct (reached_live_member _ _ _ _ V P R G Member Path) as (state & Link & _).
  inversion Link; subst. eapply SelectLocalJump.destination; eassumption.
Qed.

(** A nested caller may have local objects even though the public
    variadic function has none. Only such a caller needs the check
    that both cuts have the same outstanding declarations. *)
Lemma local_live root s l u next v : active_frame w md os a root s l u -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lc_mem next = lc_mem l -> lc_callers next = lc_callers l -> lf_fn (lc_frame next) = lf_fn (lc_frame l) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  (SelectLocalPrefix.once (lf_fn (lc_frame l)) = true -> pending_locals next = pending_locals l) ->
  untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v -> active md s next v -> SelectLocalState.live w md c next v.
Proof.
  intros State Old A B Mem CS Fn Local Later Words After.
  destruct (local_objects (lf_fn (lc_frame l))) eqn:Empty.
  { unfold SelectLocalState.live. rewrite Fn,Empty. contradiction. }
  destruct (Old ltac:(rewrite Empty; discriminate)) as (_ & _ & Body).
  eapply SelectLocalKeep.private_live; [exact Old|exact (here _ _ _ _ _ _ _ _ State)|exact After|
    exact (area _ _ _ _ _ _ _ _ State)|exact A|exact B|exact Mem|exact CS|exact Fn|].
  split; [exact Local|]. split; [|exact Words]. apply Later.
  destruct (lf_at (lc_frame l)) as [|b [pred|]|]; try exact (proj1 Body). now elim (A b).
Qed.

(** The incoming edge can rename pointers without moving their words.
    We first follow the source block to its end, then transfer the
    collector's demands across those renamings. *)
Lemma landing x eb t tag root s l pc u st locals cs m fuel v :
  let mid := enter_at (fn x) st locals cs (eb_label eb) t m fuel in
  In x (items md) -> listing os (index x) (fn x) (lowered x) (context x) -> simple_edge x eb t tag = true ->
  now_at root l pc u -> OpenLocated.open_reached effect md ge c l -> active_frame w md os a root s l u ->
  fuel < 0 -> (local_objects (fn x) = [] -> locals = []) -> local_path ge lo [] l mid ->
  bytes v = bytes u -> (forall b, lf_at (lc_frame l) <> Enter b None) -> locals = lf_locals (lc_frame l) ->
  pending_locals l = [] -> SelectLocalJump.clear (fn x) (edge_label t) ->
  active md s mid v -> private_effect s l u mid v ->
  redge_moves (context x) (eb_label eb) t tag = [] /\ exists j next,
    label_pc (output_lines os) (edge_name (context x) t) = Some j /\ cuts os md j = true /\
    (exists y, site os md y next j) /\ lreachable ge lo mid next /\ lc_mem next = lc_mem l /\
    now_at root next j v /\ OpenLocated.open_reached effect md ge c next.
Proof.
  intros mid X Listed Simple Inv Open State Neg Objects Local Bytes First Same Pending Clear Mid Eff.
  unfold simple_edge in Simple. destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
  destruct (redge_moves _ _ _ _); [|discriminate]. split; [reflexivity|].
  destruct (SelectPhi.target_site os md Unique x _ b X Listed Found) as (j & locs & rest & Label & [Cut Begin] & Insts & Empty & Site).
  pose proof Inv as [Ready Outside Origin Program Path Replay Back Anchor _ _ _ Alive Bank].
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof (ImageOrigin.initial _ _ _ Ready) as G. unfold ImageOrigin.source in G. rewrite Test in G.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ G)) as Member.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Local Path Replay Open) as (Reach & Again & More).
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  assert (Home : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Home in Simple.
  destruct (RootPhiInput.silent_phis w md ge c (fn x) st locals cs (edge_label t) (eb_label eb) m fuel b
    Valid Plain Reads Env G At Reach Found Simple) as (e & Phis & Writes).
  set (first := at_inst (fn x) st locals cs (edge_label t) (locs ++ rest) (b_jump b) m (fuel-1)).
  set (next := at_inst (fn x) st locals cs (edge_label t) rest (b_jump b) m (fuel-1)).
  assert (Step : local_path ge lo (map Single.phi_name (b_phis b)) mid first).
  { apply rt_step. split.
    2: { split; [reflexivity|]. split; [reflexivity|]. intros name Class Def d Slot.
         unfold mid in Def. cbn [enter_at lc_frame lf_fn lf_at point_defs] in Def. now rewrite Found in Def. }
    eapply lstep_local with (s0:=st) (s1:=st) (s2:=st)
      (c':=mkConfig (Semantics.mkFrame (fn x) e locals None (Exec (edge_label t) (locs ++ rest) (b_jump b))) (callers_of lo cs) m (fuel-1));
      try apply loses_same; try reflexivity.
    - apply step_next. cbn -[find_block view phis_env lo_place]. rewrite (proj2 (Z.eqb_neq fuel 0) ltac:(lia)),Found.
      cbn -[view phis_env lo_place]. unfold lo. now rewrite Phis,Insts.
    - cbn -[find_block view]. rewrite Found. exact Writes. }
  pose proof (local_locations ge lo [] (fn x) st locals cs (edge_label t) locs rest (b_jump b) m (fuel-1) Empty) as Strip.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Step Reach Again More) as (Here & Redo & Entered).
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Member Strip Here Redo Entered) as (Later & Final & Arrived).
  assert (Transfer : forall K ro, SelectRetained.body_demands w md mid v K ro -> SelectRetained.body_demands w md next v K ro).
  { intros K ro (Old & Roots & Homes).
    assert (D : exists D, LocatedLive.ready (fn x) D (Enter (edge_label t) (Some (eb_label eb)))).
    { destruct (reached_live_member _ _ _ _ Valid Plain Reads Env Member Reach) as (state & Link & _).
      inversion Link; subst. eexists; eassumption. }
    destruct D as [D R]. pose proof (SelectPollDemand.phi_demands w md K m ro v (fn x) st locals (edge_label t) (eb_label eb) b D
      Valid At R Found Simple Old) as Live. rewrite Insts in Live.
    destruct (carry_path_member _ _ _ _ _ _ Valid Plain Reads Env Member Here Strip) as (_ & _ & Keep).
    split.
    - intros n ptr Class Need Free Read d Slot. destruct (Keep n Need Class Free d Slot) as [Prev Eq].
      exact (Live n ptr Class Prev Free (eq_trans (eq_sym Eq) Read) d Slot).
    - split; intros p q ptr [Win Data].
      + apply (Roots p q ptr). split; [exact (SelectForwardWindow.block_start _ _ _ _ _ Found Insts Empty _ _ _ Win)|exact Data].
      + exact (Homes p q ptr (conj (SelectForwardWindow.block_start _ _ _ _ _ Found Insts Empty _ _ _ Win) Data)). }
  assert (Frame : frame_ready next).
  { split; [reflexivity|]. split; [exact Objects|]. split; [change (fuel-1 < 0); lia|intros; discriminate]. }
  pose proof Eff as (Mem & CS & _ & Map & Fn & _).
  assert (Words : untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v) by now apply unchanged_words.
  destruct (RootAdvance.edge_roots w md os a ge c root Test sites s l pc u mid v next
    (SelectRuntime.linked_origins _ _ Honest) Inv State ltac:(rewrite <- Fn; exact At) First Mid
    (conj Eff (ex_intro _ [] (conj Local (fixed_slots _ _ _ _ _ _ Bytes)))) Mid Eff Frame Same Words Transfer) as [New Live].
  exists j,next. split; [exact Label|]. split; [exact Cut|]. split; [now apply Site|]. split.
  { eapply rt_trans; [exact (local_run _ _ _ _ _ Step)|exact (local_run _ _ _ _ _ Strip)]. }
  split; [exact Mem|]. split; [|exact Arrived]. constructor; try assumption.
  - unfold ImageOrigin.backed. now rewrite Map.
  - destruct (RootPaths.frame _ _ _ _ _ _ _ _ Test Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (_ & _ & Saved).
    apply Saved. intros p _. now rewrite Bytes.
  - auto.
  - left. split; [exact Begin|]. apply running; [exact Frame|now exists s|exact Begin].
  - eapply local_live; [exact State|exact Alive|exact First|discriminate|exact Mem|exact CS|exact Fn|exact Same| |exact Words|exact Mid].
    intro Once. rewrite Pending. rewrite <- Fn in Once. specialize (Clear Once b Found).
    now rewrite Insts,(skip_declarations _ _ Empty) in Clear.
  - unfold balance in *. change (lf_locals (lc_frame mid) = lf_locals (lc_frame l)) in Same.
    change (SelectBank.spare w c (lf_locals (lc_frame mid) ++ flat_map (fun p => lf_locals (fst p)) (lc_callers mid)) (lc_mem mid)).
    now rewrite Same,Mem,CS.
Qed.

(** A fallthrough consumes the next label. An explicit jump instead
    reads the label table. Both paths resume at the same public cut. *)
Theorem row : AdapterCases.handles effect w md os a ge route c [] (fun x _ => fam_jump x = true).
Proof.
  intros x l pc u root Site Cut Machine Ok Inv Open Account. pose proof Site as (X & _ & Listed & Match).
  unfold fam_jump in Ok. destruct (action x) as [| | |n eb|n eb] eqn:Act; try discriminate.
  2: { unfold matches in Match. rewrite Act in Match.
    destruct Inv as [_ _ _ _ _ _ _ _ _ [[_ Phase]|(_ & (_ & _ & _ & Block) & _)] _ _ _].
    2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl). }
    destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u (_ & _ & _ & Block) _ _|l pc u r d _ _ Block|].
    4: { contradiction. }
    - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
      injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
    - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl).
    - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction. now elim (Block name (Some pred) eq_refl). }
  destruct (eb_jump eb) as [p| |] eqn:Jump; try discriminate. destruct p; try discriminate.
  match type of Jump with context [PJump ?j] => destruct j as [t| | | | |] end; try discriminate.
  destruct (jump_start x root l pc u n eb (JGoto t) Act Jump I Site Inv)
    as (s & st & locals & cs & xs & m & fuel & b & gs & -> & -> & Neg & Objects & State & Empty & E & Aligned & Here).
  set (curr := at_inst (fn x) st locals cs (eb_label eb) xs (JGoto t) m fuel) in *.
  pose proof Inv as [Ready _ _ Program Path _ _ _ _ _ _ _ _].
  pose proof (ImageOrigin.initial _ _ _ Ready) as G. unfold ImageOrigin.source in G. rewrite Test in G.
  pose proof (proj1 (PacketRoot.Generic.initial_call _ _ _ G)) as Member.
  pose proof (target _ _ _ _ _ _ _ _ _ t Program Member Path (or_introl eq_refl)) as Clear.
  pose proof (goto_local md ge (fn x) st locals cs (eb_label eb) xs t m fuel Empty) as Local.
  assert (Eff : private_effect s curr u (enter_at (fn x) st locals cs (eb_label eb) t m fuel) u).
  { split; [reflexivity|]. split; [reflexivity|]. split; [intros h cap At _; now exists h|].
    split; [reflexivity|]. split; [reflexivity|intros p Away; reflexivity]. }
  assert (Pending : pending_locals curr = []).
  { change (SelectLocalPrefix.declarations xs = []). now rewrite SelectLocalJump.prepared,Empty. }
  destruct (landing x eb t "j" root s curr (start os x) u st locals cs m fuel u X Listed Ok Inv Open State Neg Objects Local
    eq_refl ltac:(discriminate) eq_refl Pending Clear (here _ _ _ _ _ _ _ _ State) Eff)
    as (Moves & dst & next & Label & Boundary & Next & Run & Mem & Later & Arrived).
  assert (Steps : lreachable ge lo curr next) by (eapply rt_trans; [exact (local_run _ _ _ _ _ Local)|exact Run]).
  assert (End : AdapterCases.either effect w md os a ge route c c next dst u).
  { split; [reflexivity|]. split; [exact Next|]. left. exists root. split; [exact Later|]. split; [exact Arrived|now rewrite Mem]. }
  unfold emitted in Here. rewrite Act,Jump in Here. unfold rejump_lines,rpjump_lines,rselected_edge,redge in Here.
  rewrite Moves in Here. destruct (to_next t (following (lowered x) n)) eqn:Fall.
  { pose proof (SelectEdges.fallthrough _ _ _ _ _ Listed n b eb gs t Unique E Aligned Fall) as Edge.
    pose proof Aligned as (Name & _ & _ & Body & _).
    unfold jump_pc,group_lines,jump_lines in Edge. rewrite length_app, <- Body,Name,Jump in Edge.
    cbn [List.length] in Edge. rewrite Nat.add_succ_r in Edge.
    unfold rejump_lines,rpjump_lines,rselected_edge in Edge. fold (following (lowered x) n) in Edge.
    rewrite Fall,Moves,Nat.add_0_r in Edge. destruct Edge as [At Target].
    unfold edge_name in Label. rewrite Label in Target. injection Target as Eq. subst dst.
    unfold start. rewrite Act. eapply routed_label; [exact At|exact Steps|].
    replace (cuts os md _) with true by (symmetry; exact Boundary). now apply as_tree,SelectRun.leaf. }
  pose proof (Here O _ eq_refl) as At. rewrite Nat.add_0_r in At.
  eapply routed_line; [exact At|apply ordinary_here; discriminate| |].
  - exists (Basic (Amd64AuditDecode.Jump None (edge_name (context x) t))). split; [reflexivity|].
    intros p size need Touch. rewrite file_attempted_basic in Touch. discriminate.
  - intro h. assert (Go : file_step a h (start os x) (ins0 "jmp" [sym (edge_name (context x) t)]) u = Some (Go dst,u)).
    { change (option_map (fun j => (Go j,u)) (label_pc (output_lines os) (edge_name (context x) t)) = Some (Go dst,u)). now rewrite Label. }
    unfold edge_name,ins0 in Go. rewrite Go. exists next. split; [exact Steps|]. rewrite Boundary. now apply as_tree,SelectRun.leaf.
Qed.
End Jump.
