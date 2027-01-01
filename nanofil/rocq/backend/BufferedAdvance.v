(** A private instruction writes below the adapter's saved registers.
    Its [[frame]] still belongs to the public collector map. *)
From Backend Require BufferedFrame BufferedCut FixedSender FixedPublic.
From Backend Require BufferedOrigin.
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64AuditCompiler Amd64StaticUsesLines Amd64File Amd64ProcedureLoop Located LocatedAllocation Gimso
  SelectTerms SelectRep SelectDriver SelectFragment SelectRetained SelectRuntime SelectFlow SelectStack
  SelectRouting SelectInv SelectMapFlow SelectFile SelectReturn SelectWindows SelectMoves.
From Backend Require RootPaths RootSaved RootCarry RootEntry RootRecovery RootCut ColdOrigin ProviderRoot
  PacketTransfer ProviderLoan SelectLocalKeep SelectLocalHomes SelectAuxPrivate OpenLocated Ledger.
From Backend Require Import RootDemand.
Import SelectLayout SelectDriver.
Import ListNotations.
Local Open Scope Z_scope.
Section Steps.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a)
  (tail : function_call -> function_call -> Prop) (how : BufferedOrigin.binding) (c inner : function_call) (test : BufferedOrigin.buffered c = true) (sites : function_call -> Prop).
Let current := BufferedCut.current w md os a ge tail how true sites [] c inner.
Let lo := layout_of md.

(** A branch writes the slots at the end of one block. A [[phi]] can
    then change which names depend on them at the next block. *)
Lemma edge_roots_body s l u mid v next : origin_links w rt ->
  preservation w md c -> program_ok md ge -> SelectLiveness.body_history md l ->
  (tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c) + 8 <= tls (call_machine c)) ->
  (stack (call_machine inner) < stack (call_machine c) /\ tls (call_machine inner) = tls (call_machine c) /\
   limit (call_machine inner) = limit (call_machine c) /\ top_link (call_machine c) (call_machine inner) = top_link (call_machine c) (call_machine c)) ->
  resident w md c l u -> SelectLocalState.live w md c l u ->
  active_frame w md os a inner s l u ->
  In (IFunc (lf_fn (lc_frame l))) md -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  SelectRep.active md s mid v ->
  (private_effect s l u mid v /\ exists results, local_path ge lo results l mid /\ slot_flow lo s l u (lf_store (lc_frame mid)) v results) ->
  SelectRep.active md s next v -> private_effect s l u next v ->
  (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) -> untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v ->
  (forall K ro, body_demands w md mid v K ro -> body_demands w md next v K ro) ->
  active_frame w md os a inner s next v /\ resident w md c next v.
Proof.
  intros Origins Preserve Program Path Apart (Low & TLS & Limit & Top) Roots Alive State Member First Mid
    [Effect (results & Local & Slots)] After (Mem & CS & _ & Map & Fn & Bytes) Last Locals Words Transfer.
  destruct (bounds_at _ _ _ _ _ _ _ _ State) as [Height SameLimit].
  assert (Bound : within c s) by (unfold within; lia).
  pose proof (outer_change c s u v Bound Map Bytes) as Change.
  pose proof (private_metadata_by _ _ _ _ _ Preserve Change) as Meta.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  assert (New : active_frame w md os a inner s next v).
  { destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & Thread).
    eapply keep_frame_metadata; [exact Meta|lia|exact State|exact After|exact CS|exact Map|exact Fn|exact Bytes]. }
  split.
  - exact New.
  - destruct Program as (Valid & Plain & Reads & Env).
    assert (Kept : forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
      allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u v).
    { intros pl rc f Plan Ctx. unfold lo,layout_of in Words. cbn [allocated_layout lo_place] in Words.
      unfold function_placement in Words. fold f in Words. rewrite Plan,Ctx in Words.
      intros d Good Free _. exact (Words _ (slot_align _ _ _ _ Good) Free). }
    eapply RootRecovery.change_roots; [exact Preserve|exact Roots|exact Mem|exact Map|exact Change|exact Fn|exact Locals| |].
    { intros K ro _ Homes. refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s
        (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State))
        (SelectLocalState.active_base _ _ _ _ After) Homes Fn Locals _ _ _).
      - intros pl rc P C _. exact (conj (area _ _ _ _ _ _ _ _ State _ _ P C) (Kept _ _ P C)).
      - intros. now rewrite Mem.
      - intros lw cap Old. rewrite Mem. eapply home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta]. }
    intros K ro _ [Active Forward] Waiting Init Scan.
    destruct (in_body w md c l u K ro First) as [A B]. destruct (in_body w md c next v K ro Last) as [C D].
    apply A in Active. split.
    { destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & Plan & Ctx & Body).
      pose proof (body_frame _ _ _ _ _ Body) as Before.
      refine (local_map_by w md os a c inner s next u v u pl rc K (Z.lt_le_incl _ _ Low) TLS
        (links _ _ _ _ _ _ _ _ State) Preserve Origins Valid _ _ _ New Before eq_refl Bytes Map Init Meta _ _ _).
      - now rewrite Fn.
      - now rewrite Fn.
      - now rewrite Fn.
      - rewrite Fn. eapply SelectAuxPrivate.private_arrays; [exact Valid|exact Member|exact Plan|exact Ctx|exact Meta|exact Map| |exact (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)|].
        + eapply SelectAuxPrivate.live_headers; [exact Alive|exact (here _ _ _ _ _ _ _ _ State)|exact First|exact Plan|exact Ctx].
        + exact (Kept pl rc Plan Ctx).
      - rewrite Mem. rewrite (proj1 Before) in Active. intros d _. exact (flow_row _ _ _ _ _ _ _ _ _ _ _ _ Plan Ctx Slots Meta Active d).
      - now rewrite Mem. }
    destruct (Transfer K ro (local_demands_body w md ge s l u mid v K ro results Valid Plain Reads Env Path Local Slots
      (here _ _ _ _ _ _ _ _ State) Mid Meta (proj1 Effect) (conj Active Forward))) as [Live More].
    split; [exact (conj (proj2 C Live) More)|apply D]. apply B in Waiting.
    assert (Same : forall t z, suspended_demands w md c t z K ro <-> suspended_demands w md inner t z K ro).
    { intros t z. unfold suspended_demands. cbn zeta. unfold top_link in Top |- *. now rewrite TLS,Top. }
    apply Same. apply Same in Waiting.
    eapply local_callers; [exact Chain|exact Count| |exact (here _ _ _ _ _ _ _ _ State)|exact After|exact CS|now rewrite Mem|rewrite Mem; apply same_rows|exact Bytes|exact Meta|exact Waiting].
    eapply higher_chain; [exact Chain|]. intros. apply Bytes. lia.
Qed.

(** An ordinary caller supplies the same history from its entry arguments. *)
Lemma edge_roots_from s l u mid v next : origin_links w rt ->
  FixedSender.ready w md c how -> program_ok md ge -> SelectLiveness.reached md ge c l ->
  BufferedFrame.anchor w md os a tail c inner u -> resident w md c l u -> SelectLocalState.live w md c l u ->
  active_frame w md os a inner s l u ->
  In (IFunc (lf_fn (lc_frame l))) md -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  SelectRep.active md s mid v ->
  (private_effect s l u mid v /\ exists results, local_path ge lo results l mid /\ slot_flow lo s l u (lf_store (lc_frame mid)) v results) ->
  SelectRep.active md s next v -> private_effect s l u next v ->
  (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) -> untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v ->
  (forall K ro, body_demands w md mid v K ro -> body_demands w md next v K ro) ->
  active_frame w md os a inner s next v /\ resident w md c next v.
Proof.
  intros Origins Ready Program Path Anchor. pose proof Program as (V & P & R & G).
  pose proof (proj1 (FixedPublic.inputs _ _ _ _ V Ready)) as M.
  destruct (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (Low & _ & TLS & Limit & Top & _).
  destruct (FixedPublic.limits _ _ _ _ Ready test) as (_ & Apart & _).
  exact (edge_roots_body s l u mid v next Origins (FixedSender.preservation _ _ _ _ Ready) Program
    (SelectLiveness.reached_body _ _ _ _ V P R G M Path) Apart (conj Low (conj TLS (conj Limit Top)))).
Qed.

(** At the start of an item the cut supplies the public path and the
    private frame together. A branch that has already entered a poll
    supplies them separately to [edge_roots_from]. *)
Lemma edge_roots_enter s l pc u mid v next : origin_links w rt -> current l pc u ->
  active_frame w md os a inner s l u ->
  In (IFunc (lf_fn (lc_frame l))) md -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  SelectRep.active md s mid v ->
  (private_effect s l u mid v /\ exists results, local_path ge lo results l mid /\ slot_flow lo s l u (lf_store (lc_frame mid)) v results) ->
  SelectRep.active md s next v -> private_effect s l u next v ->
  (forall b, lf_at (lc_frame next) <> Enter b None) ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) -> untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v ->
  (forall K ro, body_demands w md mid v K ro -> body_demands w md next v K ro) ->
  active_frame w md os a inner s next v /\ resident w md c next v.
Proof.
  intros Origins [Ready _ _ Program Path _ _ Anchor _ _ Roots Alive _].
  exact (edge_roots_from s l u mid v next Origins Ready Program Path Anchor Roots Alive).
Qed.

(** A completed edge has already entered its target block. *)
Lemma edge_roots s l pc u mid v next : origin_links w rt -> current l pc u ->
  active_frame w md os a inner s l u ->
  In (IFunc (lf_fn (lc_frame l))) md -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  SelectRep.active md s mid v ->
  (private_effect s l u mid v /\ exists results, local_path ge lo results l mid /\ slot_flow lo s l u (lf_store (lc_frame mid)) v results) ->
  SelectRep.active md s next v -> private_effect s l u next v -> frame_ready next ->
  lf_locals (lc_frame next) = lf_locals (lc_frame l) -> untouched_words (lo_place lo (lf_fn (lc_frame l))) s u v ->
  (forall K ro, body_demands w md mid v K ro -> body_demands w md next v K ro) ->
  active_frame w md os a inner s next v /\ resident w md c next v.
Proof.
  intros Origins Now State Member First Mid Flow After Effect Frame.
  exact (edge_roots_enter s l pc u mid v next Origins Now State Member First Mid Flow After Effect
    (fun b => proj2 (proj2 (proj2 Frame)) b None)).
Qed.

(** For an ordinary instruction, the last store already describes the
    next cut. The public path advances while the adapter stays put. *)
Lemma advance s l u next v pc j : origin_links w rt -> current l pc u ->
  OpenLocated.open_reached E md ge c l -> active_frame w md os a inner s l u ->
  In (IFunc (lf_fn (lc_frame l))) md -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  SelectRep.active md s next v -> private_step ge lo s l u next v -> frame_ready next -> item_start os md j ->
  current next j v /\ OpenLocated.open_reached E md ge c next.
Proof.
  intros Origins Now Reach State Member First After [Effect (results & Local & Keep & Slots)] Frame Begin.
  pose proof Keep as (Locals & _ & Words).
  destruct (edge_roots s l pc u next v next Origins Now State Member First After
    (conj Effect (ex_intro _ results (conj Local Slots))) After Effect Frame Locals Words (fun _ _ h => h)) as [New Roots].
  destruct Now as [Ready Outside Origin Program Path Replay Back Anchor _ _ _ Alive Bank].
  destruct Effect as (Mem & CS & _ & Map & Fn & Bytes).
  pose proof (proj1 (FixedPublic.inputs _ _ _ _ (proj1 Program) Ready)) as M.
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program M Local Path Replay Reach) as (Later & Again & Open).
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (_ & Saved).
  pose proof (fun b => proj2 (proj2 (proj2 Frame)) b None) as Last.
  split; [|exact Open]. constructor; try assumption.
  - unfold FixedSender.backed. now rewrite Map.
  - exact (Saved v Bytes).
  - auto.
  - left. split; [exact Begin|]. apply running; [exact Frame|now exists s|exact Begin].
  - eapply SelectLocalKeep.private_live; [exact Alive|exact (here _ _ _ _ _ _ _ _ State)|exact After|exact (area _ _ _ _ _ _ _ _ State)|exact First|exact Last|exact Mem|exact CS|exact Fn|exact Keep].
  - unfold balance in *. now rewrite Locals,Mem,CS.
Qed.
Context (result : FileCall.exit_contract) (rep : function_call -> lconfig -> nat -> machine -> Prop).
Hypothesis leaf : forall next j v, (exists y, site os md y next j) -> current next j v ->
  OpenLocated.open_reached E md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v.
Local Open Scope nat_scope.
Lemma lift_position x s l pc u lines successor : stays_on mode lines -> origin_links w rt ->
  site os md x l pc -> current l pc u -> OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  position os (index x) (fn x) (lowered x) (context x) (lf_at (lc_frame l)) pc lines ->
  lines <> [] -> active_frame w md os a inner s l u -> (forall b, lf_at (lc_frame l) <> Enter b None) ->
  private_impl (fun _ => result c) md (BufferedOrigin.lender c) s a ge lo lines l u successor ->
  (forall j, pc < j < pc + length lines -> cuts os md j = false) ->
  (forall dst next j, lreachable ge lo l next -> successor dst next -> destination (output_lines os) (pc + length lines) dst j ->
    ordinary_cut os md j /\ (exists y, site os md y next j) /\ frame_ready next) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) rep c false l pc u.
Proof.
  intros Stay Origins (X & Fn & Listing & _) Inv Path Account Pos Nonempty State First Impl Interior Exit.
  pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Here.
  pose proof Inv as [_ _ _ _ _ _ _ Anchor].
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (Bound & _).
  unfold BufferedOrigin.lender in Impl. rewrite test in Impl.
  specialize (Impl Bound (here _ _ _ _ _ _ _ _ State)). destruct lines as [|line lines]; [contradiction|].
  refine (ProviderLoan.transfer a mode E result ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false _ pc u _).
  refine (segment_local (ProviderLoan.restricted a mode) (PacketTransfer.physical c) ge lo (cuts os md) _ _ _ l _ _ _ _ _ Stay (rt_refl _ _ _) Here eq_refl Interior (Impl pc Here)).
  intros dst next v j Reach [[Next After] Step] Dst.
  destruct (Exit dst next j Reach Next Dst) as ([Cut Begin] & Site & Frame).
  destruct (item_facts _ _ X) as (At & _). apply nth_error_In in At.
  destruct (advance s l u next v pc j Origins Inv Path State ltac:(now rewrite Fn) First After Step Frame Begin) as [Now Later].
  split; [exact Cut|]. unfold ProviderLoan.next. rewrite Cut. apply as_tree,SelectRun.leaf,leaf; try assumption.
  now rewrite (proj1 (proj1 Step)).
Qed.
End Steps.
