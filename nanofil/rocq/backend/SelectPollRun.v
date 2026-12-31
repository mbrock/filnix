(** A loop can reach the next iteration directly or after a call to
    the collector. We follow both paths from the same [[poll]] and
    recover the pointers that the next iteration and its callers need. *)

From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64Poll Amd64LoopGuard
  Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines Amd64Compiled Amd64File Located LocatedAllocation
  Gimso SelectRep SelectStack SelectFile SelectLayout SelectEdges SelectCopy SelectJump SelectReturn SelectDriver SelectInv SelectWindows
  SelectRetained SelectRuntime SelectRuntimePoll SelectPoll SelectPollWindow SelectPollStep SelectPollDemand
  SelectPollRoots SelectPollPath SelectLiveness SelectMap SelectMapHelper SelectMapPoll SelectMapLocal.
From Backend Require SelectPhi SelectSuspended SelectPollFrame SelectPair SelectEdgeState SelectLocalJump SelectMoves.
From Backend Require Import SelectFragment.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Section Loop.
Context {result : FileCall.exit_contract}.
Context {OutsideStep : OpenIR.effect}.
Context (w : world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (mode : routing a).
Let lo := layout_of md.
Let run m := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals mode))).

(** The compiler can break a cycle of [[phi]] moves by saving a
    register. Neither that save nor a move can call another file. *)
Lemma edge_stays rc p dst tag : stays_on mode (redge_moves rc p (To dst) tag).
Proof.
  unfold redge_moves. cbn [edge_label]. rewrite app_nil_r.
  destruct (build_phi_pmoves_acc _ _ _ _) as [ms|].
  2: { intros x [<-|[]] u. apply ordinary_here. discriminate. }
  unfold compile_pmoves. set (clean := drop_nop_pmoves_acc ms []).
  enough (All : forall fuel pending acc, stays_on mode acc -> stays_on mode (compile_pmoves_fuel fuel pending acc)).
  { apply All. intros x []. }
  induction fuel as [|fuel IH]; intros [|m rest] acc Safe; cbn [compile_pmoves_fuel].
  - unfold rev'. rewrite rev_append_rev,app_nil_r. intros x InX. apply Safe. now apply in_rev.
  - rewrite rev_append_rev. intros x InX. apply in_app_iff in InX as [Old|[<-|[]]].
    + apply Safe. now apply in_rev.
    + intro u. apply ordinary_here. discriminate.
  - unfold rev'. rewrite rev_append_rev,app_nil_r. intros x InX. apply Safe. now apply in_rev.
  - destruct (pick_ready_pmove _ _) as [[next tail]|]; apply IH; rewrite rev_append_rev;
      intros x InX u; apply in_app_iff in InX as [New|Old]; try now apply Safe.
    + apply in_rev in New. destruct next as [[] width [r|off|] [[src|slot|]|n|g]];
        cbn [emit_one_pmove pmv_half pmv_dst pmv_src negb load_const_reg] in New;
        repeat match type of New with
        | context [if ?b then _ else _] => destruct b
        | context [integer_immediate ?b ?n] => destruct (integer_immediate b n)
        end; repeat (destruct New as [<-|New]; [apply ordinary_here; discriminate|]); contradiction.
    + apply in_rev in New. destruct (pmv_dst m); try contradiction;
        destruct New as [<-|[]]; apply ordinary_here; discriminate.
Qed.

(** A goto still has to take its located jump. A conditional branch
    has already taken it when the processor starts the [[poll]]. Both
    paths reach the same block entry before the collector runs. *)
Theorem poll_run_by x c s u pc p tag dst st locals cs point m fuel :
  let f := fn x in let rc := context x in let pl := lowered x in
  let curr := mkLConfig (mkLFrame f st locals None point) cs m fuel in
  balance w allow_locals c (lc_frame curr) cs m ->
  program_ok md ge -> honest w rt ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> listing os (index x) f pl rc -> accepts_edge x p dst tag = true ->
  (forall j d, slot (rc_cx rc) KThread = Some d ->
    label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    interval_by (result:=result) os md a ge mode rc p tag dst j c (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) pc) ->
  (forall which, In which ["c";"n"] -> exists addr,
    symbol_address rt (origin_label (cx_name (rc_cx rc)) which) = Some addr /\ 0 <= addr < size_modulus S64) ->
  fuel < 0 -> (local_objects f = [] -> locals = []) -> (forall b, point <> Enter b None) ->
  local_path ge lo [] curr (enter_at f st locals cs p (Poll dst) m fuel) ->
  ready w md c -> returns_outside a c /\ services mode w md c -> (exists entry, label_pc (output_lines os) (call_label c) = Some entry) ->
  reached md ge c curr -> LocatedReplay.replay md ge c curr -> reaches mode c pc u ->
  backed c u -> active_frame w md os a c s curr u ->
  resident w md c curr u -> SelectLocalState.live w md c curr u -> pending_locals curr = [] ->
  SelectLocalJump.clear f dst -> run m c false curr pc u.
Proof.
  intros f rc pl curr Reserved Program Honest Built Unique X Listed Check Window Origins Neg Locals Point Jump Ready Outside Origin Path Replay Machine Map State Roots.
  intros LocalState Pending Clear. pose proof Program as (Valid & Plain & Reads & Env).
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
  destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready At) as [_ [D R]].
  set (exec := fun t => at_inst f t locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
  set (test := (pc + List.length (redge_moves rc p (To dst) tag))%nat).
  assert (Advance : forall t y, untouched_words (lo_place lo f) s u y -> SelectRep.active md s (exec t) y -> SelectLocalState.live w md c (exec t) y).
  { intros t y Kept Rep. eapply SelectLocalJump.by_moves; [exact State|exact LocalState|exact Point|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| |exact Kept|exact Rep].
    intro Once. rewrite Pending. exact (Clear Once _ Found). }
  enough (Suffix : forall t y, reaches mode c test y -> backed c y -> active_frame w md os a c s (exec t) y ->
    SelectLocalState.live w md c (exec t) y ->
    resident w md c (exec t) y -> (forall v t', t' = t \/ t' = after_poll t v -> lstep ge lo entry (exec t')) ->
    run m c false curr test y).
  { destruct (redge_moves rc p (To dst) tag) eqn:Moves in Prefix.
    2: { rewrite <- Moves in Prefix.
      destruct (SelectEdgeState.edge_trace w md os rt a ge c s x st locals cs p dst m fuel target u point _
        (SelectRuntime.linked_origins _ _ Honest) Program Ready X Found Neg Point Path Jump State Roots Map LocalState Prefix) as (post & Trace & End).
      destruct (SelectPhi.target_site os md Unique x dst target X Listed Found) as (j & _ & _ & Label & _).
      destruct (slot (rc_cx rc) KThread) as [d|] eqn:Slot.
      2: { unfold SelectPollFrame.check in Test. rewrite Slot in Test. rewrite !andb_true_iff in Test. intuition discriminate. }
      destruct (Window j d eq_refl Label) as (Here & _ & Inside & _).
      eapply SelectPair.run_trace_from_by; [apply edge_stays|exact Trace|exact Here| |].
      - intros k Range. apply Inside. unfold rpollcheck. rewrite !length_app. cbn [List.length app]. lia.
      - intros v Done Reach. destruct (End v Done) as (last & Back & After & Live & Kept & Step).
        refine (Suffix last v (Reach Machine) Back After (Advance _ _ Kept (here _ _ _ _ _ _ _ _ After)) Live _). intros z t Way. apply Step.
        fold f. rewrite Polls. destruct Way as [->| ->]; [apply loses_same|apply poll_loses]. }
    rename Prefix into Silent. rewrite <- Place in Silent. unfold test in Suffix. rewrite Moves,Nat.add_0_r in Suffix.
    refine (Suffix st u Machine Map _ (Advance _ _ (unchanged_words _ _ _ _ eq_refl) (here _ _ _ _ _ _ _ _ State)) _ _).
    - destruct State. now constructor.
    - destruct Roots as (K & ro & arrays & Kept & Exclude & [Active _] & OlderRoots & Free).
      destruct (in_body w md c curr u K ro Point) as [A B]. apply A in Active. apply B in OlderRoots.
      destruct (follow w md ge c curr entry K m ro u Valid Plain Reads Env Ready Path Jump Active) as (_ & _ & Demand).
      exists K,ro,arrays. split; [destruct Kept; now constructor|]. split; [exact Exclude|]. split; [|now split].
      apply at_cut.
      { intros pm' i j Win. pose proof (SelectForwardWindow.block_start _ _ _ [] _ Found eq_refl eq_refl _ _ _ Win) as TestEntry.
        rewrite (SelectForwardWindow.no_poll _ _ _ _ _ p TestEntry) in Polls. discriminate. }
      exact (phi_demands w md K m ro u f st locals dst p target D Valid Member R Found Silent Demand).
    - intros v t' End. exact (enter_poll w md ge c f st locals cs p dst m fuel target v t' Valid Plain Reads Env Ready Member At Neg Found Polls Silent End). }
  clear Machine Map State Roots Advance. intros t y Machine Map State Installed Roots StepAt.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  destruct Roots as (K & ro & arrays & Kept & Exclude & [Active _] & OlderRoots & Scanned & Free).
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents OlderRoots) as Wait.
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & Plan' & Ctx' & Body).
  change (Abi.lower_function sy f = Some pl') in Plan'. change (allocated_context sy f pl' = Some rc') in Ctx'.
  rewrite Plan in Plan'. injection Plan' as <-. rewrite Ctx in Ctx'. injection Ctx' as <-.
  change (body pm rc s t y) in Body. pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
  destruct (SelectPollFrame.flags w md c pm rc s t y m Ready Map Test Area Body High Limit TLS)
    as (d & Slot & Fit & Disp & Safe & Access & Word & Range & Byte).
  destruct (SelectPhi.target_site os md Unique x dst target X Listed Found)
    as (j & locs & rest & Label & [Boundary StartItem] & Insts & Skip & Next).
  destruct (Window j d Slot Label) as (_ & Code & Inside & Local & Tail).
  destruct (Origins "n" ltac:(simpl; tauto)) as (loc & Normal & Size).
  destruct (Origins "c" ltac:(simpl; tauto)) as (origin & Catch & Bound).
  pose proof (context_name _ _ _ _ Plan Ctx) as Name.
  destruct (prepare_poll w md rt c (exec t) s y ls loc "n" pl rc K ro arrays Valid Plain Reads Ready Honest Map
    Chain Parents Member Plan Ctx Test Area Body (entry_aligned _ _ _ _ _ _ _ _ State)
    ltac:(now left) ltac:(rewrite Name in Normal; exact Normal) Size Kept Active Scanned Wait)
    as (Retained & Current & Older & Slow).
  set (arg := set_reg S64 RSI loc (tested y (tls (call_machine c)) (fun _ => false))).
  set (small := plain (fun b => K b /\ traced w K arg loc m b)).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Test; rewrite !andb_true_iff in Test; tauto).
  pose proof (collect_map w md os rt a c s (exec t) y arg K ro arrays pl rc "n" loc Valid Ready
    (SelectRuntime.linked_origins _ _ Honest) Map Member Plan Ctx Framed State Kept Scanned
    (proj2 (argument_top _ _ _ _)) eq_refl eq_refl ltac:(now left) ltac:(rewrite Name in Normal; exact Normal)) as [Rows Trace].
  refine (poll_edge_by a mode ge lo (cuts os md) (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) result c curr (exec t) w md
    test pm rc p tag d y loc origin s ls t small ro arrays eq_refl Ready Honest
    (ex_intro _ os (conj Built (conj eq_refl Unique))) Outside Machine Code ltac:(intros; apply Inside; unfold test in *; lia) Local Slot Fit Disp Safe Access Word Range Byte
    Chain (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body) Retained Map (fun _ => conj Normal (conj Catch Slow)) _).
  intros v st' Arrive After Back Later Homes Frame Way.
  assert (End : st' = t \/ st' = after_poll t v) by tauto.
  set (first := at_inst f st' locals cs dst (b_insts target) (b_jump target) m (fuel-1)).
  set (out := at_inst f st' locals cs dst rest (b_jump target) m (fuel-1)).
  pose proof (StepAt v st' End) as Step.
  assert (Reach : reached md ge c first).
  { destruct At as (z & init & start & Zneg & Start & Steps). exists z,init,start. split; [exact Zneg|]. split; [exact Start|].
    eapply append_core; [exact Steps|now apply rt_step]. }
  rewrite Name in Catch.
  destruct (resume_poll w md os rt a c s (exec t) y v out pl rc ls loc origin Ready Honest State Map Back eq_refl eq_refl
    Plan Ctx Test Body ltac:(now constructor) Chain Parents Later Catch Bound (history_at _ _ _ _ _ _ _ _ After) ltac:(tauto))
    as (Resume & Lock & Same & Words).
  assert (Meta : metadata_kept w y v).
  { intros q Y. destruct (metadata_at _ _ _ _ _ _ _ _ Retained q Y), (metadata_at _ _ _ _ _ _ _ _ After q Y). split; congruence. }
  pose proof (active_after w md small m ro y v f t st' locals dst p target D (needed_layout _ Valid Plain Reads)
    Member R Found Polls End Meta ltac:(intros n off Class LowerSlot; rewrite (proj1 Frame),(proj1 (body_frame _ _ _ _ _ Body));
      apply Words; eapply (slots _ _ _ _ _ _ _ _ State _ _ n P off Plan Ctx); cbn [exec at_inst lc_frame lf_fn];
      [exact Class|rewrite <- Place; right; split; [reflexivity|exact (eq_sym LowerSlot)]]) Current) as New.
  assert (Strip : local_path ge lo [] first out) by (unfold first; rewrite Insts; now apply locations).
  destruct (follow w md ge c first out small m ro v Valid Plain Reads Env Ready Reach Strip New) as (Steps & Final & Last).
  exists first. split; [eapply rt_trans; [exact Goto|now apply rt_step]|].
  assert (Control : frame_ready out).
  { split; [reflexivity|]. split; [exact Locals|]. split; [change (fuel-1 < 0); lia|intros; discriminate]. }
  eapply Tail; [exact Steps|]. rewrite Boundary. apply local_leaf. split; [reflexivity|]. split; [now apply Next|]. constructor; try assumption.
  - pose proof (replay_local _ _ _ _ _ _ _ Program Ready Replay Jump) as Entry.
    exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_one _ _ _ _ _ _ Program Ready Entry Step eq_refl) Strip).
  - apply running; [exact Control|now exists s|exact StartItem].
  - exists small,ro,arrays. split; [destruct After; now constructor|].
    split.
    { destruct (Trace ltac:(discriminate) Installed Exclude) as [Away Saved]. split; [exact Away|].
      destruct (local_objects f) eqn:E; [apply SelectLocalHomes.absent; exact E|].
      refine (SelectLocalHomes.keep_homes _ _ _ _ _ _ _ _ _ _ _ s
        (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State))
        (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Resume)) Saved eq_refl eq_refl _ _ _).
      - intros p' r' P' C' _. change (Abi.lower_function sy f = Some p') in P'. rewrite Plan in P'. injection P' as <-.
        change (allocated_context sy f pl = Some r') in C'. rewrite Ctx in C'. injection C' as <-.
        split; [exact Area|]. intros d' Slot' _ _. now apply Words.
      - reflexivity.
      - intros lw cap Old. eapply home_change; [exact Old|reflexivity|auto|auto|exact Meta]. }
    split.
    { apply at_cut; [|exact Last]. intros pm' i j' Win.
      pose proof (SelectForwardWindow.block_start _ _ _ _ _ Found Insts Skip _ _ _ Win) as TestEntry.
      rewrite (SelectForwardWindow.no_poll _ _ _ _ _ p TestEntry) in Polls. discriminate. }
    split; [|split; [|now rewrite Lock]].
    2: { destruct Way as [[_ [B M]]|[_ (flags & z & Call & Loan & Run & ->)]].
         - exact (same_words _ _ _ _ _ _ B M Rows).
         - destruct (Slow flags) as (Bounds & _ & _ & _ & NZ & _ & Addr & _ & HighSlot & Sep & _).
           exact (slow_map w md os rt a c s (exec t) y small ro arrays pl rc ls out loc flags z origin Valid Ready Honest
             Map Member Plan Ctx State Retained Rows Chain (body_frame _ _ _ _ _ Body) Framed Call Loan Run Bounds NZ Addr HighSlot Sep Meta Back eq_refl Resume). }
    eapply waiting_intro; [exact Later|exact (here _ _ _ _ _ _ _ _ Resume)|].
    exact (waiting_change _ _ _ _ _ _ _ _ _ _ _ m Chain Older eq_refl (same_rows _ _) Meta Same).
  - eapply SelectLocalJump.cross; [exact State|exact Installed|discriminate|discriminate|reflexivity|reflexivity|reflexivity|reflexivity| | |exact (here _ _ _ _ _ _ _ _ Resume)].
    + intro Once. change (SelectLocalPrefix.declarations rest = SelectLocalPrefix.declarations (b_insts target)).
      now rewrite Insts,(skip_declarations _ _ Skip).
    + intros p' r' f' P' C'. change (Abi.lower_function sy f = Some p') in P'. rewrite Plan in P'. injection P' as <-.
      change (allocated_context sy f pl = Some r') in C'. rewrite Ctx in C'. injection C' as <-. intros d' Slot' _ _. now apply Words.
Qed.
End Loop.

(** In a single file the processor follows the file schedule at each step. *)
Definition poll_run {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :=
  @poll_run_by result OutsideStep w md os rt a ge (FileRun a hs).
End CallerMode.
