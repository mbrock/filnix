(** A call to a library uses two argument packets. The caller
    prepares the first packet. The thunk saves it across the [[getter]]
    and builds the second packet for the imported function. *)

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
From Backend Require ReturnCut Lift ExitHistory FunctionImage ImageViews DirectManifest.
From Backend Require LibraryOffer LibraryReceipt LibraryRegistered LibraryCut LibraryMixed LibraryFree.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Definition row w {rt code} (a : addresses rt code) ge (table : LibraryOffer.manifest) call sig addr :=
  let n := site_name call in exists r, table n = Some r /\ LibraryMixed.signature r = sig /\ LibraryMixed.destination r = addr /\
  LibraryMixed.params r = map arg_class (site_args call) /\ LibraryMixed.result r = Abi.result_ret (site_result call) /\
  find_fn ge n = None /\ external_target ge n = true /\ is_free_name n = false /\
  SelectRuntime.fast_object w n = Some (sig,addr) /\
  symbol_address rt (getter_symbol (name_text n)) = Some (LibraryMixed.getter r) /\
  external_at a addr = Some (LibraryMixed.key n r) /\ entry_for a addr (LibraryMixed.key n r).

Lemma checked {count} (raw : Fin.t count -> SelectCrossEdge.file) units V providers locate relocate library i D call sig r :
  let A := DirectManifest.image raw V providers i in let n := site_name call in
  LibraryMixed.bound raw units V providers locate relocate library i n sig (site_result call) (site_args call) r ->
  DirectManifest.lookup raw V providers (SelectCrossEdge.env A) n = None /\
  Abi.call_signature (site_result call) (site_args call) = Some sig /\
  row (ImageViews.active_world V i D) (SelectCrossEdge.addr A) (SelectCrossEdge.env A) (library i) call sig (LibraryMixed.destination r).
Proof.
  intros A n (Spec & _ & Miss & _ & Find & Ext & Free & Tag & Sig & Ret & Params & Fast & _ & Get & _ & Key & Entry & _).
  split; [exact Miss|]. split; [exact Sig|]. exists r. repeat (first [assumption | split]).
Qed.

Section Import.
Variable L : LinkedIR.links.
Variable OutsideStep leaf : OpenIR.effect.
Hypothesis LinkReply : LibraryMixed.bridge (extra:=extra) L leaf OutsideStep.
Local Abbreviation allow_locals := true.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv)
  (table : LibraryOffer.manifest) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.
Local Abbreviation result := (ReturnCut.result_by (Gimso.ir_runs OutsideStep) w ge).
Let cut := cuts os md.
Let routed mode := rep os md (tracking OutsideStep md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode))).
Let via mode := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (routed mode) c.

Definition route_by l call sig addr dest :=
  (SelectRuntime.outside_name md (site_name call) /\ row w a ge table call sig addr /\
    LibraryOffer.contract_at leaf w a ge table md c call /\ L ge (site_name call) = None) \/
  (site_name call = free_name /\ dest = General (SelectResult.Plain None) /\ (exists src, site_args call = [Arg P src]) /\
    local_objects (lf_fn (lc_frame l)) = [] /\ ge_free ge = free_res /\ SelectFree.free_library w a ge).

(** A registered free operation has its own rule for preserving local
    objects. Only other library calls need the caller's saved rows. *)
Lemma thunk_when_effect mode l call sig addr start exit resume pl rc dest parent before ls entry xs zs K ro arrays initial pc :
  let n := site_name call in let args := site_args call in let f := lf_fn (lc_frame l) in
  let pop := import_pop args in let lines := setup n sig args in let fast := (start + List.length lines)%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of dest))%list in let last := (resume + List.length moves)%nat in
  let links := frame_link rc parent :: ls in
  SelectRuntime.honest w rt ->
  SelectRuntime.fast_object w n = Some (sig,addr) -> route_by l call sig addr dest ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  open_reached OutsideStep md ge c l ->
  stays_on mode lines -> (forall u, SelectRuntime.word_at u (get_reg S64 RSI u) = addr -> stays mode fast_line u) ->
  inv_by w md os a ge allow_locals mode c initial pc before -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l -> frame_ready l ->
  SelectLocalState.live w md c l before -> local_roots w md c l before K ro -> (is_free_name n = false -> LibraryReceipt.rows (extra:=extra) true md ge l call xs) ->
  call_at l call -> Abi.call_signature (site_result call) args = Some sig ->
  label_pc (output_lines os) (getter_symbol (name_text n)) = None ->
  straight md os start lines -> straight md os fast [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  straight md os resume moves -> ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  line_at a (caller_pc entry) = Some resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of (lo_place lo f) rc dest -> site_result call = binding_of rc dest ->
  active_frame w md os a c parent l before -> suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> limit base <= stack entry + 8 + pop <= stack base ->
  stack entry mod 16 = 8 -> import_room args = true -> backed c entry ->
  mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w K (lc_mem l) ro before) args xs zs ->
  lf_fn (lc_frame initial) = f -> demands w md K (lc_mem l) ro before (lc_frame initial) (get_reg S64 RBP before) [] ->
  (forall J, demands w md J (lc_mem l) ro before (lc_frame initial) (get_reg S64 RBP before) [] ->
    mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w J (lc_mem l) ro before) args xs zs) ->
  packet (Abi.fast_args args) zs entry (stack entry+8) ->
  retained_on w md c l before K ro arrays -> retained_on w md c l entry K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) entry -> SelectRuntime.lock_state w (bytes entry) (tls base) = SelectRuntime.released ->
  chain md base (waiting_calls l call) entry entry links ->
  Forall2 (SelectSuspended.caller md rt entry) (waiting_calls l call) links -> callers_linked w base entry entry ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro -> Forall2 (waiting w md K (lc_mem l) ro entry) (waiting_calls l call) links -> via mode (cut start) l start entry.
Proof.
  intros n args f pop lines fast moves last links Honest Object Route Paid Actual LocalSetup LocalFast Inv Reserve Reach Replay Control LocalState Homes Effects At Sig
    Getter [Setup Clear] Pair Label End Tail Cut Next Addr Plan Ctx Framed NZ Home Res State Suspended SP Floor Align Room Map
    Given Initial Demands Pack Input Old Heap Slots Lock Chain Saved Linked Frames All.
  pose proof Inv as [Ready _ _ _ _ Back _ _ Program]. pose proof Program as (V & Plain & Reads & Env).
  assert (Outside : SelectRuntime.imported w n = true /\ exists b, SelectRuntime.function_lower w n = Some b).
  { destruct Route as [[OutsideName _]|(Name & _ & _ & _ & _ & _ & _ & _ & Imported & Lower & _)].
    - exact (SelectRuntime.initial_import _ _ _ Ready n OutsideName).
    - unfold n. now rewrite Name. }
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart.
  assert (Low : 0 <= limit base - stack_slack).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _].
    unfold base. now rewrite Init. }
  pose proof (SelectStubRun.setup_run w md a c lo l args n (prefix_name n sig ++ ".fail") sig (prefix_name n sig ++ ".generic")
    (prefix_name n sig) addr zs entry (lc_mem l) Honest Ready Outside Getter Object (history_at _ _ _ _ _ _ _ _ Heap)
    Thread Limit ltac:(fold base; lia) (mixed_fit _ _ _ _ _ _ _ _ Given) Input (proj2 Floor) (proj1 Floor) Align Room Low
    ltac:(intros p A B; fold base in A,B; apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold base; lia)) as Trace.
  fold lines in Trace.
  assert (Positive : (0 < List.length lines)%nat) by apply Nat.lt_0_succ.
  assert (Run : fragment result a c ge lo (fun dst here u => dst = None /\ here = l /\ via mode (cut fast) l fast u) lines start l entry).
  { refine (SelectSpill.trace_fragment a c lo l ge start lines entry _ _ ltac:(discriminate) Trace _).
    intros u (MapU & SameU & Hist & Lower & Access & Word & Push & Space & Packet). exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|].
    specialize (LocalFast u Word).
    set (k := address_of a (S fast)). set (child := push_address u k).
    destruct (Packet k) as (Saves & Size & Al & Map' & Same & TLS & Lim & Passed). fold child in Saves,Size,Al,Map',Same,TLS,Lim,Passed.
    unfold route_by in Route. fold n args f in Route.
    destruct Route as [(_ & (r & Row & Tag & Target & Classes & Return & Find & Global & Free & _ & Get & Key & EntryFor) & Imports & Miss)|
      (Name & -> & [src Args] & Objects & FreeOp & Find & Global & Free & _ & _ & (target' & Obj & Local & External) & Lib)].
    2: {
      rewrite Name,Obj in Object. injection Object as _ <-.
      rewrite Name in Lower. change (site_result call = CVoid) in Res.
      assert (Pop : pop = 0) by (unfold pop; rewrite Args; reflexivity).
      rewrite Pop in SP,Floor. rewrite Args in Size. change (stack child + 8 + 0 + 32 + 24 = stack entry) in Size.
      assert (SPU : stack child = stack u - 8) by now apply pushed_stack.
      pose proof (before_push entry u k Space ltac:(lia) Saves) as SavedU.
      assert (Range : limit base - stack_slack + 8 <= stack u <= stack entry) by (unfold stack_slack; lia).
      assert (ThreadU : tls u = tls base) by exact TLS.
      destruct (thunk_roots w md rt c l entry u _ _ K ro arrays V Plain Reads Ready Honest Chain Saved Linked Map Heap Slots Lock All
        Range ThreadU MapU SameU) as (ChainU & Top & Links & BackU & HeapU & FreeU & AllU & _ & ScanU).
      assert (Meta : SelectRuntime.metadata_kept w before u).
      { intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ HeapU x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C D].
        now rewrite A,B,C,D. }
      rewrite Args in Given,Passed.
      assert (Packed : mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l)))
        (SelectRuntime.home_lower w K (lc_mem l) ro u) [Arg P src] xs zs).
      { eapply transfer_mixed; [exact Given|]. intros lw cap Root.
        eapply home_change; [eassumption|reflexivity|auto|auto|auto|exact Meta]. }
      destruct (free_packet _ _ _ _ _ _ _ _ _ _ _ _ ge k Packed Passed) as (p & Values & Data & Cap).
      assert (Site : SelectFreeStep.invocation md ge l call src p).
      { split; [exact (proj1 Control)|]. split; [unfold call_at in At; fold n args in At; now rewrite Name,Args,Res in At|]. auto 6. }
      assert (Offer : SelectFree.offered w c K (lc_mem l) ro arrays u p).
      { split; [fold base; lia|]. split; [replace (stack u) with (stack entry - 56) by lia; rewrite Zminus_mod,Align; reflexivity|].
        split; [exact ThreadU|]. split.
        - transitivity (limit entry); [|exact Limit]. unfold limit. rewrite ThreadU,Thread. apply read_at_agree.
          intros i I. change (0 <= i < 8) in I. apply SameU. fold base in Apart |- *. lia.
        - split; [unfold SelectRuntime.reg64_at; rewrite (proj1 (proj1 SavedU)); fold base; lia|].
          split; [exact Lower|]. split; [exact Data|]. split; [exact Cap|]. split; [exact Hist|].
          split; [apply (objects_at _ _ _ _ _ _ _ _ HeapU u eq_refl); intros; now split|].
          split; [exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ HeapU)))))|].
          split; [exact (protected_at _ _ _ _ _ _ _ _ HeapU)|]. split.
          + exact (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ HeapU)).
          + destruct (registered_entry _ _ _ Ready) as (_ & _ & Away & _). intros x X. exact (proj1 (Away x X)). }
      assert (Classified : SelectMap.mapped_slots w base K (lc_mem l) u).
      { split; [unfold SelectMap.outer_mapped; rewrite MapU; exact (proj1 Slots)|exact (proj2 ScanU)]. }
      pose proof (free_call_run (OutsideStep:=OutsideStep) (allow_locals:=allow_locals) (result:=result) w md os a ge c l call src p fast u entry parent before pl rc ls K ro arrays (out n sig) exit resume target'
        Program Ready Reach Replay Control Objects At Res Site Honest Access Word Local External Label Addr Plan Ctx Framed NZ State Back
        Suspended ltac:(lia) SavedU ThreadU Top ChainU Links BackU Frames AllU HeapU Classified FreeU Offer (Lib _ _ _ _ _ _ _ Offer)) as Transfer.
      unfold last,moves in Cut,Next. unfold moves in Tail. rewrite Pop in Tail,Cut,Next.
      pose proof (LibraryFree.receipt (extra:=extra) OutsideStep L w md os a ge c parent rc resume l call _ exit fast u src result
        FreeOp Find Global (proj1 Control) (proj1 (proj2 Site)) Paid Transfer) as Returned.
      exact (LibraryCut.import_effect (extra:=extra) L OutsideStep w md os a ge c mode parent rc (General (SelectResult.Plain None)) 0 resume l call _ exit fast u initial pc before LocalFast Inv Reserve Tail Cut Next End Label Pair Returned Actual). }
    set (b := Binding (LibraryMixed.key n r) (mkFunc n n (Abi.result_ret (site_result call))
      (map (fun k => (k,n)) (map arg_class args)) []) ge).
    assert (Params : map fst (fn_params (callee b)) = map arg_class args).
    { unfold b. cbn [callee fn_params]. rewrite map_map. apply map_id. }
    assert (Site : external_site ge (config_of lo l) call).
    { split; [exact (proj1 Control)|]. split; [exact At|]. split; [exact Find|now split]. }
    assert (Link : LibraryOffer.identified w a ge table call b u).
    { unfold LibraryOffer.identified. cbn zeta. fold n args. rewrite Word.
      split.
      { exists r. split; [exact Row|]. split; [reflexivity|]. split; [now rewrite Tag,Target|].
        split; [exact Get|]. split; [symmetry; exact Target|]. split; [now rewrite Target|].
        split; [now rewrite Params|exact Return]. }
      split; [exact Find|]. split; [exact Global|]. split; [exact Free|]. split; [reflexivity|].
      split; [unfold b; destruct (site_result call); reflexivity|]. split; [reflexivity|]. split; [exact Params|].
      split; [exists sig; split; [exact Sig|unfold b,LibraryMixed.key; cbn [symbol_name]; now rewrite Tag]|].
      split; [exact Lower|]. split; [exact (proj1 (SelectRuntime.linked_functions _ _ Honest n _ Lower))|].
      exact (conj Access EntryFor). }
    pose proof (proj1 (import_inputs _ _ _ _ _ _ _ _ _ Given Params)) as Pos.
    destruct (import_bounds _ _ _ _ _ Room Pos (proj1 Floor) eq_refl Size) as (_ & LowChild & Fits & _).
    destruct (thunk_roots w md rt c l entry child _ _ K ro arrays V Plain Reads Ready Honest Chain Saved Linked Map Heap Slots Lock All
      ltac:(fold base; lia) TLS Map' Same) as (Chain' & Top & Links & Back' & Heap' & Free' & All' & Registered & Scan).
    assert (Meta : SelectRuntime.metadata_kept w before child).
    { intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Heap' x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C D].
      now rewrite A,B,C,D. }
    pose proof Suspended as (_ & _ & [_ Level] & Above & _).
    destruct (SelectLibraryLocals.save_locals w md os rt a c l call parent before entry child ls pl rc K ro
      State (fun _ => conj (SelectImportRoots.direct_at _ _ At) (conj LocalState Homes)) Frames Plan Ctx Framed Level Meta
      ltac:(intros x X; rewrite (suspended_stack _ _ _ _ _ _ _ _ Chain' x (conj (Z.le_trans _ _ _ Level (proj1 X)) (proj2 X))); exact (Above x X))) as [Arrays Rows].
    specialize (Registered Arrays).
    assert (Packed : mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l)))
      (SelectRuntime.home_lower w K (lc_mem l) ro child) args xs zs).
    { eapply transfer_mixed; [exact Given|]. intros lw cap Root.
      eapply home_change; [eassumption|reflexivity|auto|auto|auto|exact Meta]. }
    destruct (placed_cons _ _ _ _ (proj1 Pair)) as [Here More]. destruct (placed_cons _ _ _ _ More) as [Jump _].
    set (F := SelectImportEntry.import_context md c l call b k child links K ro arrays).
    assert (Origin : SelectCrossMap.provenance w md c F (SelectImport.invoke b xs (lc_mem l) u k)).
    { pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ child Chain Saved ltac:(intros; apply Same; lia)) as Counts.
      pose proof (metadata_at _ _ _ _ _ _ _ _ Heap') as Images.
      pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
      fold base in Top,Scan.
      assert (Eq : SelectRuntime.top child = top_link base child) by
        (change (top_link child child = top_link base child); unfold top_link; now rewrite TLS).
      split; [exact V|]. split; [exact Ready|]. split; [reflexivity|]. split; [reflexivity|].
      split; [change (stack child < stack base); lia|].
      split; [exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap'))|]. split.
      { change (SelectCrossMap.rows w md base child (SelectRuntime.top child)). rewrite Eq,Top.
        exact (SelectCrossMap.suspended_rows _ _ _ _ _ _ _ _ Ready Origins Images Chain' Counts ltac:(lia)). }
      split; [change (SelectMap.outer_mapped base child); unfold SelectMap.outer_mapped; rewrite Map'; exact (proj1 Slots)|].
      destruct (here _ _ _ _ _ _ _ _ State) as (p & q & P & Q & Body).
      change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
      change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
      pose proof (body_frame _ _ _ _ _ Body) as Frame.
      destruct Suspended as (_ & Keep & Order & _ & Bounds & Parent & Head & _).
      assert (First : SelectRuntime.top child = frame_link rc parent).
      { rewrite Eq,Top. unfold top_link at 1. rewrite Parent. fold (top_link parent entry).
        now rewrite Head,(frame_top _ _ _ Frame),Framed. }
      assert (Nonzero : SelectRuntime.top child <> 0) by congruence.
      unfold links in Counts. inversion Counts as [|? ? ? ? Caller _].
      destruct Caller as (Fn & _ & _ & which & Kind & Symbol).
      change (In (IFunc f) md) in Fn.
      assert (Loaded : SelectMapOrigin.loaded w child (SelectRuntime.saved_origin child) (Amd64Survives.entry_plan f pl)).
      { unfold SelectRuntime.saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),First.
        exact (SelectMapOrigin.loaded_origin _ _ _ _ _ _ _ _ _ Ready Origins Images Fn Plan Kind Symbol). }
      assert (Shape : SelectMap.scan_shape w child (tls child) (stack child+8) (SelectRuntime.top child) (SelectRuntime.saved_origin child)).
      { unfold SelectRuntime.saved_origin. rewrite (proj2 (Z.eqb_neq _ _) Nonzero),Eq,TLS. exact (proj1 Scan). }
      assert (Held : SelectRep.intact rc parent before child).
      { intros cell Cell offset Within. rewrite Same; [exact (Keep _ Cell _ Within)|]. right. specialize (Bounds _ Cell). lia. }
      set (J := SelectCrossMap.live w K child (lc_mem l)).
      assert (Live : demands w md J (lc_mem l) ro before (lc_frame initial) (get_reg S64 RBP before) []).
      { eapply SelectCrossCaller.live_demands with (s:=parent) (pl:=pl) (rc:=rc) (K:=K);
          [exact V|now rewrite Initial|now rewrite Initial|now rewrite Initial|exact First|exact Nonzero|now rewrite Initial|exact Shape|exact Frame|exact Held|exact Demands]. }
      specialize (Pack J Live).
      assert (Small : mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w J (lc_mem l) ro child) args xs zs).
      { eapply transfer_mixed; [exact Pack|]. intros lw cap Root.
        eapply home_change; [eassumption|reflexivity|auto|auto|auto|exact Meta]. }
      exact (SelectCrossCaller.sources_from_live w F (SelectImport.invoke b xs (lc_mem l) u k) _ _ _ _ _ _ Small Params Passed). }
    destruct (LibraryRegistered.outside_call_run (extra:=extra) (allow_locals:=allow_locals) (result:=result) L OutsideStep leaf LinkReply w md os a ge table c l call b fast u entry parent before pl rc ls K ro arrays dest xs zs (out n sig) exit resume
      Program Ready Reach Replay Control LocalState (Effects Free) Site Imports Miss Paid Origin Link Here Jump Label Addr (proj1 Floor) Plan Ctx Framed NZ Home Res State Back
      Suspended SP Saves Size Room Packed Passed Al Back' Lim TLS Heap' Free' Chain' Top Frames All' Arrays Rows Links Registered
      (SelectRuntime.linked_origins _ _ Honest) Scan) as (_ & _ & Transfer).
    exact (LibraryCut.import_effect (extra:=extra) L OutsideStep w md os a ge c mode parent rc dest pop resume l call _ exit fast u initial pc before LocalFast Inv Reserve Tail Cut Next End Label Pair Transfer Actual). }
  rewrite Clear by lia. unfold via.
  refine (placed_local (OutsideStep:=OutsideStep) mode c ge lo cut (routed mode) _ fast l _ lines start l entry
    LocalSetup (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Clear; unfold fast in *; lia) Run).
  intros dst here u j _ (-> & -> & Done) To. change (j = fast) in To. now subst j.
Qed.

(** Callers that already supply every row can use the same rule
    without inspecting the name of the library function. *)
Lemma thunk_effect mode l call sig addr start exit resume pl rc dest parent before ls entry xs zs K ro arrays initial pc :
  let n := site_name call in let args := site_args call in let f := lf_fn (lc_frame l) in
  let pop := import_pop args in let lines := setup n sig args in let fast := (start + List.length lines)%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of dest))%list in let last := (resume + List.length moves)%nat in
  let links := frame_link rc parent :: ls in
  SelectRuntime.honest w rt ->
  SelectRuntime.fast_object w n = Some (sig,addr) -> route_by l call sig addr dest ->
  ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  open_reached OutsideStep md ge c l ->
  stays_on mode lines -> (forall u, SelectRuntime.word_at u (get_reg S64 RSI u) = addr -> stays mode fast_line u) ->
  inv_by w md os a ge allow_locals mode c initial pc before -> balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l -> frame_ready l ->
  SelectLocalState.live w md c l before -> local_roots w md c l before K ro -> LibraryReceipt.rows (extra:=extra) true md ge l call xs ->
  call_at l call -> Abi.call_signature (site_result call) args = Some sig ->
  label_pc (output_lines os) (getter_symbol (name_text n)) = None ->
  straight md os start lines -> straight md os fast [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  straight md os resume moves -> ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  line_at a (caller_pc entry) = Some resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> home_of (lo_place lo f) rc dest -> site_result call = binding_of rc dest ->
  active_frame w md os a c parent l before -> suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> limit base <= stack entry + 8 + pop <= stack base ->
  stack entry mod 16 = 8 -> import_room args = true -> backed c entry ->
  mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w K (lc_mem l) ro before) args xs zs ->
  lf_fn (lc_frame initial) = f -> demands w md K (lc_mem l) ro before (lc_frame initial) (get_reg S64 RBP before) [] ->
  (forall J, demands w md J (lc_mem l) ro before (lc_frame initial) (get_reg S64 RBP before) [] ->
    mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w J (lc_mem l) ro before) args xs zs) ->
  packet (Abi.fast_args args) zs entry (stack entry+8) ->
  retained_on w md c l before K ro arrays -> retained_on w md c l entry K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) entry -> SelectRuntime.lock_state w (bytes entry) (tls base) = SelectRuntime.released ->
  chain md base (waiting_calls l call) entry entry links ->
  Forall2 (SelectSuspended.caller md rt entry) (waiting_calls l call) links -> callers_linked w base entry entry ->
  SelectLibraryLocals.prior_frames w md c l parent before ls K ro -> Forall2 (waiting w md K (lc_mem l) ro entry) (waiting_calls l call) links -> via mode (cut start) l start entry.
Proof.
  intros n args f pop lines fast moves last links Honest Object Route Paid Actual LocalSetup LocalFast Inv Reserve Reach Replay Control LocalState Homes Effects.
  exact (thunk_when_effect mode l call sig addr start exit resume pl rc dest parent before ls entry xs zs K ro arrays initial pc
    Honest Object Route Paid Actual LocalSetup LocalFast Inv Reserve Reach Replay Control LocalState Homes (fun _ => Effects)).
Qed.
End Import.
Definition route L w md os {rt} (a : addresses rt (output_lines os)) :=
  route_by L (OpenIR.E_roots extra) w md os a.
Definition thunk_segment_when L w md os {rt} (a : addresses rt (output_lines os)) :=
  thunk_when_effect L _ _ (LibraryMixed.ordinary (extra:=extra) L) w md os a.
Definition thunk_segment_by L w md os {rt} (a : addresses rt (output_lines os)) :=
  thunk_effect L _ _ (LibraryMixed.ordinary (extra:=extra) L) w md os a.
End PrivateRoots.
