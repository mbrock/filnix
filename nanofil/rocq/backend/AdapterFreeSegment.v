(** The [[thunk]] passes the pointer and its lower in registers. We
    show that the library can borrow the stack below the adapter while
    the collector still sees the public caller's roots. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64Procedure Amd64Step
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64AllocatedHome
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectStack SelectReturn SelectCall SelectDriver
  SelectInv SelectMoves SelectResult SelectRetained SelectProjection SelectInvoke SelectPacket SelectRoutes
  OpenIR OpenLocated OpenReplay SelectImportRoots SelectImportResult SelectImport SelectImportPacket SelectOutsideCall
  SelectReservation SelectImportSegment SelectStubRoots SelectStubLive SelectOutsideForm SelectWire SelectFreePacket SelectFreeCall SelectImportLane.
From Backend Require Import SelectMixed SelectMixedWire SelectRouting.
From Backend Require SelectLibrary SelectLibraryLocals SelectLocalState SelectLocalJump SelectLocalPrefix.
From Backend Require SelectRuntime SelectSuspended SelectStubRun SelectThunkExit SelectSpill SelectTrace SelectLocal SelectMixedCaller SelectPollPath
  SelectCrossCaller SelectCrossMap SelectImportEntry SelectMapOrigin SelectMap.
From Backend Require Import SelectImportRun SelectTrack SelectTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Ledger RootDelivery RootSaved RootCarry RootSegment RootScan ProviderRoot PacketTransfer PacketRoot AdapterCases BufferEntry ImageOrigin.
From Backend Require AdapterFreeSetup RootSendLinks AdapterFreeCall AdapterFreeReturn.
Section Import.
Context {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result).
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c root : function_call).
Let base := call_machine c.
Let private := call_machine root.
Let lo := layout_of md.
Let cut := cuts os md.
Let routed mode := AdapterCases.either OutsideStep w md os a ge mode c.
Let via mode := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut (routed mode) c.
Lemma thunk_segment_by mode l call sig addr start exit resume pl rc parent before ls entry xs zs K ro arrays initial pc src :
  let n := site_name call in let args := site_args call in let f := lf_fn (lc_frame l) in
  let pop := import_pop args in let lines := setup n sig args in let fast := (start + List.length lines)%nat in
  let moves := (release pop ++ rfast_result rc Registers (SelectCall.channel None))%list in let last := (resume + List.length moves)%nat in
  let links := frame_link rc parent :: ls in
  SelectRuntime.honest w rt ->
  PacketRoot.adapter c = true -> SelectRuntime.fast_object w n = Some (sig,addr) ->
  n = free_name -> args = [Arg P src] -> local_objects f = [] -> SelectFree.free_library w a ge ->
  stays_on mode lines -> (forall u, SelectRuntime.word_at u (get_reg S64 RSI u) = addr -> stays mode fast_line u) ->
  RootDelivery.indexed_with w md os a ge root true OutsideStep mode c initial pc before ->
  open_reached OutsideStep md ge c l -> reached md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) -> balance w true c (lc_frame l) (lc_callers l) (lc_mem l) ->
  frame_ready l -> call_at l call ->
  label_pc (output_lines os) (getter_symbol (name_text n)) = None ->
  straight md os start lines -> straight md os fast [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  straight md os resume moves -> ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  line_at a (caller_pc entry) = Some resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> site_result call = CVoid ->
  active_frame w md os a root parent l before -> suspended md private (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> limit private <= stack entry + 8 + pop <= stack private ->
  stack entry mod 16 = 8 -> import_room args = true -> PacketRoot.backed c entry ->
  mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w K (lc_mem l) ro before) args xs zs ->
  packet (Abi.fast_args args) zs entry (stack entry+8) ->
  retained_on w md c l before K ro arrays -> retained_on w md c l entry K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) entry -> SelectRuntime.lock_state w (bytes entry) (tls base) = SelectRuntime.released ->
  chain md private (waiting_calls l call) entry entry links ->
  Forall2 (SelectSuspended.caller md rt entry) (waiting_calls l call) links -> callers_linked w private entry entry ->
  (chain md private (lc_callers l) parent before ls /\ waiting_all w md K (lc_mem l) ro before (lc_callers l) ls /\ SelectRuntime.metadata_kept w base before) ->
  (forall x, RootSaved.window c root x -> bytes entry x = bytes before x) ->
  Forall2 (waiting w md K (lc_mem l) ro entry) (waiting_calls l call) links -> via mode (cut start) l start entry.
Proof.
  intros n args f pop lines fast moves last links Honest Adapter Object Name Args Objects
    (Find & Global & Free & Imported & Lowered & (target' & Obj & Local & External) & Lib) LocalSetup LocalFast Inv Actual Reach Replay Bank Reserve Control At
    Getter [Setup Clear] Pair Label End Tail Cut Next Addr Plan Ctx Framed NZ Res State Suspended SP Floor Align Room Map
    Given Input Old Heap Slots Lock Chain Saved Linked Frames Sent All.
  pose proof Inv as [[Facts _ _ Program _ _ Back Anchor _ _ _ _ _] _]. pose proof Program as (V & Plain & Reads & Env).
  unfold ImageOrigin.backed,ImageOrigin.lent in Back. rewrite Adapter in Back.
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Anchor) as Ready.
  destruct (RootCarry.lookup _ _ _ _ _ _ Adapter _ Anchor) as (apc & PC & Found).
  pose proof (RootSaved.root _ _ _ _ Ready) as Root.
  pose proof (ProviderRoot.below _ _ Root) as Less. fold base private in Less.
  pose proof Root as (_ & (_ & _ & _ & _ & T & Lim0 & _) & _). fold base private in T,Lim0.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread). fold private in High,Limit,Thread.
  destruct (RootSaved.limits _ _ _ _ Ready) as (Low & Apart & _). fold base in Low,Apart.
  assert (Outside : SelectRuntime.imported w n = true /\ exists b, SelectRuntime.function_lower w n = Some b) by now rewrite Name.
  pose proof (AdapterFreeSetup.setup_run c w md a root lo l args n (prefix_name n sig ++ ".fail") sig (prefix_name n sig ++ ".generic")
    (prefix_name n sig) addr zs entry (lc_mem l) Honest Ready Outside Getter Object (history_at _ _ _ _ _ _ _ _ Heap)
    Thread Limit ltac:(fold private; lia) (mixed_fit _ _ _ _ _ _ _ _ Given) Input (proj2 Floor) (proj1 Floor) Align Room ltac:(fold private;lia)
    ltac:(intros p A B; fold private in A,B; apply (RootScan.stack_word _ _ _ _ _ (RootSaved.ready _ _ _ _ Ready) Map); fold base; lia)) as Trace.
  fold lines in Trace.
  assert (Positive : (0 < List.length lines)%nat) by apply Nat.lt_0_succ.
  assert (Run : fragment result a root ge lo (fun dst here u => dst = None /\ here = l /\ via mode (cut fast) l fast u) lines start l entry).
  { refine (SelectSpill.trace_fragment a root lo l ge start lines entry _ _ ltac:(discriminate) Trace _).
    intros u (MapU & SameU & Hist & Lower & Access & Word & Push & Space & Packet). exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|].
    specialize (LocalFast u Word).
    set (k := address_of a (S fast)). set (child := push_address u k).
    destruct (Packet k) as (Saves & Size & Al & Map' & Same & TLS & Lim & Passed). fold child in Saves,Size,Al,Map',Same,TLS,Lim,Passed.
      rewrite Name,Obj in Object. injection Object as _ <-.
      rewrite Name in Lower. change (site_result call = CVoid) in Res.
      assert (Pop : pop = 0) by (unfold pop; rewrite Args; reflexivity).
      rewrite Pop in SP,Floor. rewrite Args in Size. change (stack child + 8 + 0 + 32 + 24 = stack entry) in Size.
      assert (SPU : stack child = stack u - 8) by now apply pushed_stack.
      pose proof (before_push entry u k Space ltac:(lia) Saves) as SavedU.
      assert (Range : limit base - stack_slack + 8 <= stack u <= stack entry) by (unfold stack_slack; lia).
      assert (ThreadU : tls u = tls base) by exact (eq_trans TLS T).
      destruct (RootSendLinks.sent_links_by w md rt c root l entry u _ _ K ro arrays V Plain Reads Ready Honest Chain Saved Linked Map Heap Slots Lock All
        (proj1 Range) ltac:(lia) MapU ltac:(intros;apply SameU;assumption) TLS) as (ChainU & Top & Links & BackU & HeapU & FreeU & AllU & _ & ScanU & Kept).
      assert (Meta : SelectRuntime.metadata_kept w before u).
      { intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ HeapU x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C D].
        now rewrite A,B,C,D. }
      rewrite Args in Given,Passed.
      assert (Packed : mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l)))
        (SelectRuntime.home_lower w K (lc_mem l) ro u) [Arg P src] xs zs).
      { eapply transfer_mixed; [exact Given|]. intros lw cap Home.
        eapply home_change; [eassumption|reflexivity|auto|auto|auto|exact Meta]. }
      destruct (free_packet _ _ _ _ _ _ _ _ _ _ _ _ ge k Packed Passed) as (p & Values & Data & Cap).
      assert (Site : SelectFreeStep.invocation md ge l call src p).
      { split; [exact (proj1 Control)|]. split; [unfold call_at in At; fold n args in At; now rewrite Name,Args,Res in At|]. auto 6. }
      assert (Offer : SelectFree.offered w (PacketTransfer.physical c) K (lc_mem l) ro arrays u p).
      { unfold SelectFree.offered. cbn [PacketTransfer.physical call_machine]. split; [fold base; lia|]. split; [replace (stack u) with (stack entry - 56) by lia; rewrite Zminus_mod,Align; reflexivity|].
        split; [exact ThreadU|]. split.
        - transitivity (limit entry); [|exact (eq_trans Limit Lim0)]. unfold limit. rewrite ThreadU,Thread,T. apply read_at_agree.
          intros i I. change (0 <= i < 8) in I. apply SameU. fold private. lia.
        - split; [unfold SelectRuntime.reg64_at; rewrite (proj1 (proj1 SavedU)); fold base; lia|].
          split; [exact Lower|]. split; [exact Data|]. split; [exact Cap|]. split; [exact Hist|].
          split; [apply (objects_at _ _ _ _ _ _ _ _ HeapU u eq_refl); intros; now split|].
          split; [exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ HeapU)))))|].
          split; [exact (protected_at _ _ _ _ _ _ _ _ HeapU)|]. split.
          + exact (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ HeapU)).
          + destruct (PacketRoot.Generic.registered_confined _ _ _ (RootSaved.ready _ _ _ _ Ready)) as (outer & _ & Away).
            intros x X H. exact (proj2 (Away x X) (proj2 (PacketTransfer.physical_loan c x Adapter) H)). }
      assert (Classified : SelectMap.mapped_slots w base K (lc_mem l) u).
      { split; [unfold SelectMap.outer_mapped; rewrite MapU; exact (proj1 Slots)|exact (proj2 ScanU)]. }
      pose proof (AdapterFreeCall.free_call_run (result:=result) w md os a ge c root l call src p fast u entry parent before pl rc ls K ro arrays (out n sig) exit resume target'
        Program Ready Reach Replay Control Objects At Res Site Honest Access Word Local External Label Addr Plan Ctx Framed NZ State Back
        Suspended ltac:(lia) SavedU ThreadU Top ChainU Links BackU Frames AllU HeapU Classified FreeU Offer (Lib _ _ _ _ _ _ _ Offer)) as Transfer.
      unfold last,moves in Cut,Next. unfold moves in Tail. rewrite Pop in Tail,Cut,Next.
      exact (AdapterFreeReturn.leave LocalExit w md os a ge c root mode parent rc resume l call _ exit fast u initial pc before Adapter (proj1 Inv) Actual Bank Reserve
        ltac:(intros;rewrite Kept,Sent;auto) LocalFast Tail Cut Next End Label Pair Transfer). }
  rewrite Clear by lia. unfold via.
  refine (RootSegment.placed_local (OutsideStep:=OutsideStep) mode c ge lo cut (routed mode) _ fast l _ lines start l entry
    LocalSetup (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Clear; unfold fast in *; lia)
    (RootSegment.adapter_fragment LocalExit c root a ge lo _ _ _ _ _ apc Root ltac:(now rewrite PC) Run)).
  intros dst here u j _ (-> & -> & Done) To. change (j = fast) in To. now subst j.
Qed.
End Import.
