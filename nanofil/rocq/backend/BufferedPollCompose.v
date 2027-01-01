(** A conditional branch can enter a [[poll]] after it has consumed
    the branch instruction. The public IR path has already advanced
    even though the machine has not reached its next cut. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64Poll Amd64LoopGuard
  Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64Compiled Amd64File Located LocatedAllocation
  Gimso SelectRep SelectStack SelectFile SelectLayout SelectEdges SelectCopy SelectJump SelectReturn SelectDriver SelectInv SelectWindows
  SelectRetained SelectRuntime SelectRuntimePoll SelectPoll SelectPollStep SelectPollDemand
  SelectPollRoots SelectPollPath SelectLiveness SelectMap SelectMapHelper SelectMapPoll SelectMapLocal SelectFragment SelectRouting.
From Backend Require BufferedAccess BufferedBase BufferedFrame FixedSender FixedPublic BufferedScan BufferedOrigin SelectLocalJump
  OpenLocated Ledger BufferEntry RootPollWindow SelectPollRun RootJump RootPhi RootRoutes RootPush
  RootEntry BufferedPollRoots BufferedPollMoves BufferedPollEdge BufferedPollResume BufferedPollMap BufferedPollPrepare BufferedPhiInput.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
From Backend Require Import SelectLocalKeep SelectLocalPrefix SelectLocalState SelectMoves SelectTerms SelectFlow SelectEdgeState SelectPhiBindings.
From Backend Require Import RootPollRun RootPollMoves.
Local Open Scope Z_scope.
Section Loop.
Context (E : OpenIR.effect) (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a) (how : BufferedOrigin.binding).
Let lo := layout_of md.

(** Once the edge has installed the incoming values, the collector
    needs the physical stack loan and the live slots. It need not know
    whether the public call converted any arguments. *)
Lemma collect (result : FileCall.exit_contract) x c inner s pc p tag dst st locals cs m fuel target D curr post t y :
  let f := fn x in let rc := context x in let pl := lowered x in
  let entry := enter_at f st locals cs p (Poll dst) m fuel in
  let exec := fun z => at_inst f z locals cs dst (b_insts target) (b_jump target) m (fuel-1) in
  let test := (pc + List.length (redge_moves rc p (To dst) tag))%nat in
  program_ok md ge -> honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In x (items md) -> listing os (index x) f pl rc ->
  find_block dst (fn_blocks f) = Some target -> polls_into f p dst = true ->
  SelectPollFrame.check (allocated_placement f pl rc) rc = true ->
  (forall j d, slot (rc_cx rc) KThread = Some d -> label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    RootPollWindow.interval_by (OutsideStep:=E) (result:=result) os md a ge mode rc p tag dst j c post pc) ->
  BufferedAccess.setup w md c inner -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  LocatedLive.ready f D (Enter dst (Some p)) -> body_history md entry -> lc_mem curr = m -> lreachable ge lo curr entry ->
  reaches mode c test y -> FixedSender.backed c y -> active_frame w md os a inner s (exec t) y ->
  SelectLocalState.live w md c (exec t) y -> resident w md c (exec t) y ->
  (forall v z, z = t \/ z = after_poll t v -> lstep ge lo entry (exec z)) ->
  (forall j v z rest, let out := at_inst f z locals cs dst rest (b_jump target) m (fuel-1) in
    (exists i, SelectDriver.site os md i out j) -> item_start os md j ->
    local_path ge lo (pointers (b_phis target)) entry (exec z) -> local_path ge lo [] (exec z) out ->
    FixedSender.backed c v -> (forall q, stack s <= q < stack (call_machine c)+8 -> bytes v q = bytes y q) ->
    active_frame w md os a inner s out v -> resident w md c out v -> SelectLocalState.live w md c out v -> post c out j v) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) post c false curr test y.
Proof.
  intros f rc pl entry exec test (Valid & Plain & Reads & Env) Honest Built Unique X Listed Found Polls Test Window
    Setup Outside R At Mem Goto Machine Map State Installed Roots StepAt Finish.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Initial.
  pose proof (fun which => SelectFamilies.origin_address md os a Built x which X) as Origins.
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (sy := Abi.module_symbols md). fold sy f pl rc in Plan,Ctx. fold f in Member.
  set (pm := function_placement sy f).
  assert (Place : pm = allocated_placement f pl rc) by (unfold pm,function_placement; now rewrite Plan,Ctx).
  rewrite <- Place in Test.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct Roots as (K & ro & arrays & Kept & Exclude & [Active _] & OlderRoots & Scanned & Free).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  assert (Swap : forall l z R, suspended_demands w md c l z R ro <-> suspended_demands w md inner l z R ro).
  { intros. unfold suspended_demands. cbv zeta. unfold top_link in *. now rewrite T,Top. }
  apply Swap in OlderRoots.
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents OlderRoots) as Wait.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & Plan' & Ctx' & Body).
  change (Abi.lower_function sy f = Some pl') in Plan'. change (allocated_context sy f pl' = Some rc') in Ctx'.
  rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. injection Ctx' as <-.
  change (body pm rc s t y) in Body. pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (BufferedPollPrepare.flags_access w md c inner pm rc s t y m Setup Map Test Area Body ltac:(lia) ltac:(lia) ltac:(lia))
    as (d & Slot & Fit & Disp & Safe & Access & Word & Range & Byte).
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
  destruct (Window j d Slot Label) as (_ & Code & Inside & Local & Tail).
  destruct (Origins "n" ltac:(simpl; tauto)) as (loc & Normal & Size).
  destruct (Origins "c" ltac:(simpl; tauto)) as (origin & Catch & Bound).
  fold rc in Normal,Catch.
  pose proof (context_name _ _ _ _ Plan Ctx) as Name.
  destruct (BufferedPollRoots.prepare_poll w md rt c inner (exec t) s y ls loc "n" pl rc K ro arrays Valid Plain Reads Setup Honest Map
    Chain Parents Member Plan Ctx Test Area Body (entry_aligned _ _ _ _ _ _ _ _ State)
    ltac:(now left) ltac:(rewrite Name in Normal; exact Normal) Size Kept Active Scanned Wait)
    as (Retained & Current & Older & Slow).
  set (arg := set_reg S64 RSI loc (tested y (tls (call_machine c)) (fun _ => false))).
  set (small := scanned w K arg loc m).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Test; rewrite !andb_true_iff in Test; tauto).
  pose proof (BufferedAccess.preserve _ _ _ Initial) as Preserve.
  pose proof (proj1 (BufferedScan.active_shape_access w md os rt a inner c s (exec t) y K ro arrays Valid Setup (SelectRuntime.linked_origins _ _ Honest) Map Member State Kept (proj1 Scanned))) as Shape.
  pose proof (collect_map_by w md os rt a c inner s (exec t) y arg K ro arrays pl rc "n" loc Valid Preserve
    (SelectRuntime.linked_origins _ _ Honest) T Shape Member Plan Ctx Framed State Kept Scanned
    (proj2 (argument_top _ _ _ _)) eq_refl eq_refl ltac:(now left) ltac:(rewrite Name in Normal; exact Normal)) as [Rows Trace].
  refine (BufferedPollEdge.poll_edge_by (OutsideStep:=E) a mode ge lo (cuts os md) post result c inner curr (exec t) w md
    test pm rc p tag d y loc origin s ls t small ro arrays Mem Setup Honest
    (ex_intro _ os (conj Built (conj eq_refl Unique))) Outside Machine Code ltac:(intros; apply Inside; unfold test in *; lia) Local Slot Fit Disp ltac:(now rewrite Mem) Access Word Range Byte
    Chain (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body) Retained Map (fun _ => conj Normal (conj Catch Slow)) _).
  intros v st' Arrive After Back Later Homes Frame Way.
  assert (End : st' = t \/ st' = after_poll t v) by tauto.
  set (first := at_inst f st' locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
  set (out := at_inst f st' locals cs dst rest (b_jump target) m (fuel-1)).
  pose proof (StepAt v st' End) as Step.
  rewrite Name in Catch.
  assert (Meta : metadata_kept w y v).
  { intros q Y. destruct (metadata_at _ _ _ _ _ _ _ _ Retained q Y), (metadata_at _ _ _ _ _ _ _ _ After q Y). split; congruence. }
  destruct (BufferedPollResume.resume_poll w md os rt a c inner s (exec t) y v out pl rc ls loc origin Setup Honest State Map Back eq_refl eq_refl
    Plan Ctx Test Body ltac:(now constructor) Chain Parents Later Catch Bound (history_at _ _ _ _ _ _ _ _ After) Meta ltac:(tauto))
    as (Resume & Lock & Same & Words).
  pose proof (active_after w md small m ro y v f t st' locals dst p target D (needed_layout _ Valid Plain Reads)
    Member R Found Polls End Meta ltac:(intros n off Class LowerSlot; rewrite (proj1 Frame),(proj1 (body_frame _ _ _ _ _ Body));
      apply Words; eapply (slots _ _ _ _ _ _ _ _ State _ _ n P off Plan Ctx); cbn [exec at_inst lc_frame lf_fn];
      [exact Class|rewrite <- Place; right; split; [reflexivity|exact (eq_sym LowerSlot)]]) Current) as New.
  assert (Strip : local_path ge lo [] first out) by (unfold first; rewrite Insts; now apply locations).
  exists first. split; [eapply rt_trans; [exact Goto|now apply rt_step]|].
  pose proof (RootPhi.written md ge _ _ _ _ _ _ _ _ _ _ Valid Member Found Step) as Written.
  destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env At Written) as (Reach & _).
  destruct (carry_path_body _ _ _ _ _ Valid Plain Reads Env Reach Strip) as (_ & _ & Carry).
  assert (Last : demands w md small m ro v (lc_frame out) (get_reg S64 RBP v) []).
  { intros n ptr Class Need FreeD Read off Lower. destruct (Carry n Need Class FreeD off Lower) as [Prev Eq].
    rewrite Eq in Read. exact (New n ptr Class Prev FreeD Read off Lower). }
  eapply Tail; [exact (local_run _ _ _ _ _ Strip)|]. rewrite Boundary. apply as_tree, SelectRun.leaf.
  refine (Finish j v st' rest (Next _ _ _ _ _) StartItem Written Strip Back Same Resume _ _).
  - exists small,ro,arrays. split; [destruct After; now constructor|].
    split.
    { destruct (Trace ltac:(discriminate) Installed Exclude) as [Away Saved]. split; [exact Away|].
      destruct (local_objects f) eqn:Empty; [apply SelectLocalHomes.absent; exact Empty|].
      refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s
        (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State))
        (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Resume)) Saved eq_refl eq_refl _ _ _).
      - intros p' r' P' C' _. change (Abi.lower_function sy f = Some p') in P'. rewrite Plan in P'. injection P' as <-.
        change (allocated_context sy f pl = Some r') in C'. rewrite Ctx in C'. injection C' as <-.
        split; [exact Area|]. intros d' Slot' _ _. now apply Words.
      - reflexivity.
      - intros lw cap Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta]. }
    split.
    { apply at_cut; [|exact Last]. intros pm' i j' Win.
      pose proof (SelectForwardWindow.block_start _ _ _ _ _ Found Insts Skip _ _ _ Win) as TestEntry.
      rewrite (SelectForwardWindow.no_poll _ _ _ _ _ p TestEntry) in Polls. discriminate. }
    split; [|split; [|now rewrite Lock]].
    2: { destruct Way as [[_ [B M]]|[_ (flags & z & Call & Loan & Run & ->)]].
         - exact (same_words _ _ _ _ _ _ B M Rows).
         - destruct (Slow flags) as (Bounds & _ & _ & _ & NZ & _ & Addr & _ & HighSlot & Sep & _).
           exact (BufferedPollMap.slow_map w md os rt a c inner s (exec t) y small ro arrays pl rc ls out loc flags z origin Valid Setup Honest
             Map Member Plan Ctx State Retained Rows Chain (body_frame _ _ _ _ _ Body) Framed Call Loan Run Bounds NZ Addr HighSlot Sep Meta Back eq_refl Resume). }
    apply Swap. eapply waiting_intro; [exact Later|exact (here _ _ _ _ _ _ _ _ Resume)|].
    exact (waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Older eq_refl (same_rows _ _) Meta ltac:(intros; apply Same; lia)).
  - eapply cross; [exact State|exact Installed|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| | |exact (here _ _ _ _ _ _ _ _ Resume)].
    + intro Once. change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations (b_insts target)).
      now rewrite Insts,(skip_declarations _ _ Skip).
    + intros p' r' f' P' C'. change (Abi.lower_function sy f = Some p') in P'. rewrite Plan in P'. injection P' as <-.
      change (allocated_context sy f pl = Some r') in C'. rewrite Ctx in C'. injection C' as <-. intros d' Slot' _ _. now apply Words.
Qed.
Let sites := BufferedBase.support w md os a mode.
Let result := BufferedBase.checked E w ge.

(** Both paths through the poll resume at the same destination with the new block's inputs. *)
Theorem run : forall x c inner s u pc p tag dst st locals cs point m fuel
  (post : function_call -> lconfig -> nat -> machine -> Prop),
  let f := fn x in let rc := context x in let pl := lowered x in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  BufferedOrigin.buffered c = true -> balance w true c (lc_frame curr) cs m ->
  program_ok md ge -> honest w rt ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) f pl rc -> accepts_edge x p dst tag = true ->
  (forall j d, slot (rc_cx rc) KThread = Some d ->
    label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    RootPollWindow.interval_by (OutsideStep:=E) (result:=result) os md a ge mode rc p tag dst j c post pc) ->
  (forall which, In which ["c";"n"] -> exists addr,
    symbol_address rt (origin_label (cx_name (rc_cx rc)) which) = Some addr /\ 0 <= addr < size_modulus S64) ->
  fuel < 0 -> (local_objects f = [] -> locals = []) -> (forall b, point <> Enter b None) ->
  local_path ge lo [] curr (enter_at f st locals cs p (Poll dst) m fuel) ->
  FixedSender.ready w md c how -> returns_outside a c /\ sites c -> (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c curr -> LocatedReplay.replay md ge c curr -> reaches mode c pc u ->
  FixedSender.backed c u -> BufferedBase.anchor w md os a how c inner u -> active_frame w md os a inner s curr u ->
  resident w md c curr u -> SelectLocalState.live w md c curr u -> pending_locals curr = [] ->
  SelectLocalJump.clear f dst -> OpenLocated.open_reached E md ge c curr -> Ledger.account w (call_memory c) m ->
  (forall next j v, (exists y, SelectDriver.site os md y next j) -> BufferedBase.current w md os a how ge sites [] c inner next j v ->
    OpenLocated.open_reached E md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> post c next j v) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) post c false curr pc u.
Proof.
  intros x c inner s u pc p tag dst st locals cs point m fuel post f rc pl curr Adapter Reserved Program Honest Built Unique X Listed Check Window Origins Neg Locals Point Jump Ready Outside Origin Path Replay Machine Map Anchor State Roots LocalState Pending Clear Open Account Finish.
  pose proof (BufferedBase.start w md os a how c inner u Adapter Ready Anchor) as Ordinary.
  pose proof (BufferedAccess.prepared _ _ _ _ Ordinary) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Ordinary) as Initial.
  pose proof (BufferedBase.member _ _ _ Initial) as Fn.
  pose proof Program as (Valid & Plain & Reads & Env).
  unfold accepts_edge in Check. fold f rc pl in Check.
  destruct (find_block dst (fn_blocks f)) as [target|] eqn:Found; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[Polls Test] Prefix].
  destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  set (sy := Abi.module_symbols md). fold sy f pl rc in Plan,Ctx. fold f in Member.
  set (pm := function_placement sy f).
  assert (Place : pm = allocated_placement f pl rc) by (unfold pm,function_placement; now rewrite Plan,Ctx).
  rewrite <- Place in Test.
  set (entry := enter_at f st locals cs p (Poll dst) m fuel).
  pose proof (local_run _ _ _ _ _ Jump) as Goto.
  assert (At : reached md ge c entry).
  { destruct Path as (z & init & start & Zneg & Start & Steps). exists z,init,start. split; [exact Zneg|]. split; [exact Start|].
    eapply append_core; eassumption. }
  destruct (RootPush.reached_ready _ _ _ _ Valid Plain Reads Env Fn At) as [_ [D R]].
  set (exec := fun t => at_inst f t locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
  set (test := (pc + List.length (redge_moves rc p (To dst) tag))%nat).
  assert (Advance : forall t y, untouched_words (lo_place lo f) s u y -> SelectRep.active md s (exec t) y -> SelectLocalState.live w md c (exec t) y).
  { intros t y Kept Rep. eapply RootJump.local_live; [exact State|exact LocalState|exact Point|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |exact Kept|exact Rep].
    intro Once. rewrite Pending. exact (Clear Once _ Found). }
  enough (Suffix : forall t y, reaches mode c test y -> FixedSender.backed c y -> BufferedBase.anchor w md os a how c inner y -> active_frame w md os a inner s (exec t) y ->
    SelectLocalState.live w md c (exec t) y ->
    resident w md c (exec t) y -> (forall v t', t' = t \/ t' = after_poll t v -> lstep ge lo entry (exec t')) ->
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) post c false curr test y).
  { destruct (redge_moves rc p (To dst) tag) eqn:Moves in Prefix.
    2: { rewrite <- Moves in Prefix.
      destruct (BufferedPollMoves.edge_trace w md os rt a ge c inner s x st locals cs p dst m fuel target u point _
        (SelectRuntime.linked_origins _ _ Honest) Program Ready Adapter Anchor X Found Neg Point Path Jump State Roots Map LocalState Prefix) as (done & Trace & End).
      destruct (SelectPhi.target_site os md Unique x dst target X Listed Found) as (j & _ & _ & Label & _).
      destruct (slot (rc_cx rc) KThread) as [d|] eqn:Slot.
      2: { unfold SelectPollFrame.check in Test. rewrite Slot in Test. rewrite !andb_true_iff in Test. intuition discriminate. }
      destruct (Window j d eq_refl Label) as (Here & _ & Inside & _).
      eapply RootRoutes.run_trace_from_by; [apply SelectPollRun.edge_stays|exact Trace|exact Here| |].
      - intros k Range. apply Inside. unfold rpollcheck. rewrite !length_app. cbn [List.length app]. lia.
      - intros v Done Reach. destruct (End v Done) as (last & Back & Saved & After & Live & Kept & Step).
        refine (Suffix last v (Reach Machine) Back Saved After (Advance _ _ Kept (here _ _ _ _ _ _ _ _ After)) Live _). intros z t Way. apply Step.
        fold f. rewrite Polls. destruct Way as [->| ->]; [apply loses_same|apply poll_loses]. }
    rename Prefix into Silent. rewrite <- Place in Silent. unfold test in Suffix. rewrite Moves,Nat.add_0_r in Suffix.
    refine (Suffix st u Machine Map Anchor _ (Advance _ _ (unchanged_words _ _ _ _ eq_refl) (here _ _ _ _ _ _ _ _ State)) _ _).
    - destruct State. now constructor.
    - destruct Roots as (K & ro & arrays & Kept & Exclude & [Active _] & OlderRoots & Free).
      destruct (in_body w md c curr u K ro Point) as [A B]. apply A in Active. apply B in OlderRoots.
      destruct (RootPollMoves.follow w md ge c curr entry K m ro u Valid Plain Reads Env Fn Path Jump Active) as (_ & _ & Demand).
      exists K,ro,arrays. split; [destruct Kept; now constructor|]. split; [exact Exclude|]. split; [|now split].
      apply at_cut.
      { intros pm' i j Win. pose proof (SelectForwardWindow.block_start _ _ _ [] _ Found eq_refl eq_refl _ _ _ Win) as TestEntry.
        rewrite (SelectForwardWindow.no_poll _ _ _ _ _ p TestEntry) in Polls. discriminate. }
      exact (phi_demands w md K m ro u f st locals dst p target D Valid Member R Found Silent Demand).
    - intros v t' End. destruct (BufferedPhiInput.silent_phis md ge c f st locals cs dst p m fuel target Valid Plain Reads Env (FixedPublic.inputs _ _ _ _ Valid Ready) Member At Found Silent) as (e & Phis & Writes).
      eapply enter_written; try eassumption. rewrite Polls. destruct End as [->| ->]; [apply loses_same|apply poll_loses]. }
  clear Machine Map Anchor State Roots Advance. intros t y Machine Map Anchor State Installed Roots StepAt.
  rewrite Place in Test.
  refine (collect result x c inner s pc p tag dst st locals cs m fuel target D curr post t y Program Honest Built Unique X Listed
    Found Polls Test Window Setup Outside R (reached_body _ _ _ _ Valid Plain Reads Env Fn At) eq_refl Goto
    Machine Map State Installed Roots StepAt _).
  intros j v z rest out Next StartItem Written Strip Back Same Resume New Alive.
  assert (Control : frame_ready out).
  { split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate]. }
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Fn Jump Path Replay Open) as (A1 & B1 & C1).
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Fn Written A1 B1 C1) as (A2 & B2 & C2).
  destruct (RootEntry.paths _ _ _ _ _ _ _ Program Fn Strip A2 B2 C2) as (Final & Again & Arrived).
  eapply Finish; [exact Next| |exact Arrived|exact Account].
  constructor; try assumption.
  - apply (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor).
    pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Anchor) as (_ & _ & _ & _ & _ & _ & Keep).
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
    intros q Q. unfold BufferedFrame.window in Q. rewrite Same by lia. now apply Keep.
  - auto.
  - left. split; [exact StartItem|]. apply running; [exact Control|now exists s|exact StartItem].
Qed.
End Loop.
