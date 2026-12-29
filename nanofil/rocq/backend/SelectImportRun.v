(** A call to another file uses two argument packets. The caller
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
From Backend Require Import SelectMixed SelectMixedWire.
From Backend Require SelectLibrary.
From Backend Require SelectNamedGetter SelectRuntime SelectSuspended SelectStubRun SelectThunkExit SelectSpill SelectTrace SelectLocal SelectMixedCaller SelectPollPath
  SelectCrossCaller SelectCrossMap SelectImportEntry SelectMapOrigin SelectMap.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma transfer_mixed rc s u e R (S : Z -> cap -> Prop) args xs zs : mixed rc s u e R args xs zs ->
  (forall lw cap, R lw cap -> S lw cap) -> mixed rc s u e S args xs zs.
Proof. intros Given Transfer. induction Given; [constructor|eapply scalar|apply pointer]; auto. Qed.

Section Import.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc)
  (table : imports) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.
Context {result : FileCall.exit_contract}.
Let cut := cuts os md.
Let rel := rep os md (inv w md os a ge).
Let run := segment FileCall.owned result a hs ge lo cut rel c.

Definition dispatch n args dest res :=
  (exists b, table n = Some b /\ fn_ret (callee b) = Abi.result_ret res /\
    map fst (fn_params (callee b)) = map arg_class args) \/
  (n = free_name /\ dest = General (Plain None) /\ (exists src, args = [Arg P src]) /\ SelectFree.required md).

Lemma thunk_segment {extended} l call sig addr start exit resume pl rc dest parent before ls entry xs zs K ro arrays initial pc :
  let n := site_name call in let args := site_args call in let f := lf_fn (lc_frame l) in
  let pop := import_pop args in let lines := setup n sig args in let fast := (start + List.length lines)%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of dest))%list in let last := (resume + List.length moves)%nat in
  let links := frame_link rc parent :: ls in
  SelectRuntime.honest w rt -> SelectLibrary.open_links_for extended OutsideStep w table rt _ a md ge c ->
  inv w md os a ge c initial pc before -> reached md ge c l -> open_replay LinkedIR.E_boundary md ge c l -> frame_ready l ->
  local_objects f = [] ->
  call_at l call -> dispatch n args dest (site_result call) -> Abi.call_signature (site_result call) args = Some sig ->
  SelectRuntime.fast_object w n = Some (sig,addr) -> label_pc (output_lines os) (getter_symbol (name_text n)) = None ->
  straight md os start lines -> straight md os fast [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  straight md os resume moves -> ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  (resume < List.length (output_lines os))%nat -> caller_pc entry = address_of a resume ->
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
  Forall2 (waiting w md K (lc_mem l) ro entry) (waiting_calls l call) links -> run (cut start) l start entry.
Proof.
  intros n args f pop lines fast moves last links Honest [[Lookup _] [[Imports _] [_ [Library _]]]] Inv Reach Replay Control Objects At Route Sig Object
    Getter [Setup Clear] Pair Label End Tail Cut Next Bound Addr Plan Ctx Framed NZ Home Res State Suspended SP Floor Align Room Map
    Given Initial Demands Pack Input Old Heap Slots Lock Chain Saved Linked All.
  pose proof Inv as [Ready _ _ _ _ Back _ _ Program]. pose proof Program as (V & Plain & Reads & Env).
  assert (Outside : SelectRuntime.imported w n = true /\ exists b, SelectRuntime.function_lower w n = Some b).
  { destruct Route as [(b & Row & _)|(-> & _ & _ & Required)].
    - apply (SelectRuntime.initial_import _ _ _ Ready). exact (proj1 (Lookup n b Row)).
    - destruct (Library Required) as (_ & _ & _ & Import & Lower & _). auto. }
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
  assert (Run : fragment result a c ge lo (fun dst here u => dst = None /\ here = l /\ run (cut fast) l fast u) lines start l entry).
  { refine (SelectSpill.trace_fragment a c lo l ge start lines entry _ _ ltac:(discriminate) Trace _).
    intros u (MapU & SameU & Hist & Lower & Access & Word & Push & Space & Packet). exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|].
    set (k := address_of a (S fast)). set (child := push_address u k).
    destruct (Packet k) as (Saves & Size & Al & Map' & Same & TLS & Lim & Passed). fold child in Saves,Size,Al,Map',Same,TLS,Lim,Passed.
    destruct Route as [(b & Row & Ret & Params)|(Name & -> & [src Args] & Required)].
    2: {
      destruct (Library Required) as (Find & Global & Free & _ & _ & (target' & Obj & Local & External) & Lib).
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
        eapply home_change; [eassumption|reflexivity|auto|auto|exact Meta]. }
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
          split; [exact (protected_at _ _ _ _ _ _ _ _ HeapU)|]. split.
          + exact (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ HeapU)).
          + destruct (registered_entry _ _ _ Ready) as (_ & _ & Away & _). intros x X. exact (proj1 (Away x X)). }
      assert (Classified : SelectMap.mapped_slots w base K (lc_mem l) u).
      { split; [unfold SelectMap.outer_mapped; rewrite MapU; exact (proj1 Slots)|exact (proj2 ScanU)]. }
      pose proof (free_call_run (result:=result) w md os a ge c l call src p fast u entry parent before pl rc ls K ro arrays (out n sig) exit resume target'
        Program Ready Reach Replay Control Objects At Res Site Honest Access Word Local External Label Bound Addr Plan Ctx Framed NZ State Back
        Suspended ltac:(lia) SavedU ThreadU Top ChainU Links BackU AllU HeapU Classified FreeU Offer (Lib _ _ _ _ _ _ _ Offer)) as Transfer.
      unfold last,moves in Cut,Next. unfold moves in Tail. rewrite Pop in Tail,Cut,Next.
      exact (import_return w md os a ge hs c parent rc (General (SelectResult.Plain None)) 0 resume l call _ exit fast u initial pc before Inv Objects Tail Cut Next End Label Pair Transfer). }
    destruct (Lookup n b Row) as (_ & Find & Global & _ & Free & Name & Reporter & Check & FastEntry).
    rewrite Object in FastEntry. destruct FastEntry as (Found & Fixed & Sym & EntryFor).
    assert (Site : external_site ge (config_of lo l) call).
    { split; [exact (proj1 Control)|]. split; [exact At|]. split; [exact Find|now split]. }
    assert (Link : resolved w rt a ge table call b u).
    { unfold resolved. cbn zeta. fold n args. unfold SelectRuntime.word_at in Word. rewrite Word.
      refine (conj Row (conj Find (conj Global (conj Free (conj Name (conj Found (conj Fixed (conj Ret (conj Params _))))))))).
      split; [now exists sig|]. split; [exact Lower|]. split; [exact (proj1 (SelectRuntime.linked_functions _ _ Honest n _ Lower))|].
      auto. }
    pose proof (proj1 (import_inputs _ _ _ _ _ _ _ _ _ Given Params)) as Pos.
    destruct (import_bounds _ _ _ _ _ Room Pos (proj1 Floor) eq_refl Size) as (_ & LowChild & Fits & _).
    destruct (thunk_roots w md rt c l entry child _ _ K ro arrays V Plain Reads Ready Honest Chain Saved Linked Map Heap Slots Lock All
      ltac:(fold base; lia) TLS Map' Same) as (Chain' & Top & Links & Back' & Heap' & Free' & All' & Registered & Scan).
    assert (Meta : SelectRuntime.metadata_kept w before child).
    { intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Heap' x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C D].
      now rewrite A,B,C,D. }
    assert (Packed : mixed rc parent before (view (lo_place lo f) (lf_store (lc_frame l)))
      (SelectRuntime.home_lower w K (lc_mem l) ro child) args xs zs).
    { eapply transfer_mixed; [exact Given|]. intros lw cap Root.
      eapply home_change; [eassumption|reflexivity|auto|auto|exact Meta]. }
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
        eapply home_change; [eassumption|reflexivity|auto|auto|exact Meta]. }
      exact (SelectCrossCaller.sources_from_live w F (SelectImport.invoke b xs (lc_mem l) u k) _ _ _ _ _ _ Small Params Passed). }
    destruct (outside_call_run (result:=result) w md os a ge table c l call b fast u entry parent before pl rc ls K ro arrays dest xs zs (out n sig) exit resume
      Program Ready Reach Replay Control Objects Site Imports Origin Link Here Jump Label Bound Addr (proj1 Floor) Plan Ctx Framed NZ Home Res State Back
      Suspended SP Saves Size Room Packed Passed Al Back' Lim TLS Heap' Free' Chain' Top All' Links Registered
      (SelectRuntime.linked_origins _ _ Honest) Scan) as (_ & _ & Transfer).
    exact (import_return w md os a ge hs c parent rc dest pop resume l call _ exit fast u initial pc before Inv Objects Tail Cut Next End Label Pair Transfer). }
  rewrite Clear by lia. unfold run.
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rel _ fast l _ lines start l entry
    (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Clear; unfold fast in *; lia) Run).
  intros dst here u j _ (-> & -> & Done) To. change (j = fast) in To. now subst j.
Qed.

(** The local call pushes a return address but does not create an IR
    frame. We advance over any source locations when the processor
    enters the thunk and stay at the call until it returns. *)
Theorem transmit_segment (LocalExit : SelectCall.local_exit result) s u pc f st label lead rest j cs m fuel pl rc d n symbol args xs zs start :
  let res := binding_of rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st [] None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st [] None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st [] None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws symbol in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of d))%list in
  SelectRuntime.honest w rt -> amd64_reaches a c pc u ->
  inv w md os a ge c initial pc u -> active_frame w md os a c s initial u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  import_room args = true ->
  mixed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c initial u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  label_pc (output_lines os) symbol = Some start ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> placed_at (output_lines os) resume moves ->
  (forall ls entry K ro arrays, let links := frame_link rc s :: ls in
    amd64_reaches a c start entry -> reached md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
    (resume < List.length (output_lines os))%nat -> caller_pc entry = address_of a resume ->
    frame_link rc s <> 0 -> frame_link rc s <> tls s + 16 -> active_frame w md os a c s l u ->
    suspended md base cs s u ls rc entry entry -> stack entry + 8 + pop = stack u ->
    stack u = get_reg S64 RBP entry - depth rc -> limit base <= stack u <= stack base ->
    stack entry mod 16 = 8 -> mapped entry = mapped u -> (forall p, stack u <= p -> bytes entry p = bytes u p) ->
    active_demands w md c initial u K ro -> packet ws zs entry (stack entry+8) ->
    retained_on w md c l u K ro arrays -> retained_on w md c l entry K ro arrays ->
    SelectMap.mapped_slots w base K m u -> SelectMap.mapped_slots w base K m entry ->
    SelectRuntime.lock_state w (bytes entry) (tls base) = SelectRuntime.released ->
    chain md base (waiting_calls l call) entry entry links ->
    Forall2 (SelectSuspended.caller md rt entry) (waiting_calls l call) links -> callers_linked w base entry entry ->
    Forall2 (waiting w md K m ro entry) (waiting_calls l call) links -> run (cut start) l start entry) ->
  run false initial pc u.
Proof.
  intros res call insts initial l lf ws pop lines resume moves Honest Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth
    Room Given Label Len Here Inside Tail Next.
  pose proof Inv as [Ready _ _ Path Replay Back _ (K & ro & arrays & Heap & _ & [Active _] & Older & Slots & Free) Program].
  pose proof Program as (V & Plain & Reads & Env).
  pose proof State as [(p & q & P & Q & Body) Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (SelectLocal.call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & Push & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { rename Tail into At. unfold moves,release in At. destruct (pop >? 0),d as [[]| | ]; specialize (At 0%nat _ eq_refl);
      rewrite Nat.add_0_r in At; apply nth_error_Some; congruence. }
  pose proof (SelectLocal.private_bounds md f pl rc s u V Member Plan Ctx Framed Area) as Bounds.
  destruct (current_call w md os a c s f cs Cont) as (parent & Eq & Borrow).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread). fold base in High,SameLimit,SameThread.
  pose proof (limit_apart _ _ _ _ _ _ _ Ready Chain) as Separate.
  assert (LowStack : 0 <= limit base - stack_slack).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & LowStack & _) & _)] _].
    unfold base. now rewrite Init. }
  destruct (wire_layout ws) as (_ & _ & Al & Nonneg & _). change (pop mod 16 = 0) in Al. change (0 <= pop) in Nonneg.
  assert (Space : 0 <= pop <= stack_slack - 16).
  { pose proof Room as R. unfold import_room in R. apply Z.leb_le in R. fold pop in R. pose proof (import_alloc_nonnegative args). lia. }
  assert (AccessAll : forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true).
  { intros. apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold base; lia. }
  pose proof (local_locations ge lo [] f st [] cs label lead insts j m fuel Skip) as Loc.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u V Plain Reads Env Ready Path Loc Active) as (Prefix & Reach & Live).
  pose proof (import_transmit (result:=result) md base a parent ge pc initial l lf (mkPending res None)
    args xs zs (fun lw cap => forall K ro, active_demands w md c initial u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    pl rc u ls off symbol start Prefix) as Run.
  cbn zeta in Run. rewrite <- Eq in Run. fold ws pop in Run.
  specialize (Run Chain Plan Ctx Body Area Given Slot Fits Low Bot Pos Access Label Bound Room ltac:(lia) (proj2 Range) Floor
    AccessAll ltac:(lia) Limit ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) Framed NZ Sep).
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment result a c ge lo post lines pc initial u) end.
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct lines; [unfold resume,SelectCall.continuation in Len; cbn in Len; lia|].
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rel _ resume initial _ _ pc initial u
    (rt_refl _ _ _) Here (eq_sym Len) Inside (SelectNamedGetter.follows a c ge lo result _ _ _ _ _ _ Here (eq_sym Len) Machine Outer)).
  intros dst next entry where' _ [(-> & -> & Address & SP & Base & Map & Bytes & [Saved Child] & Packet) Route] To.
  specialize (Route _ To).
  change (label_pc (output_lines os) symbol = Some where') in To. rewrite Label in To. injection To as <-.
  fold pop in SP. assert (Aligned' : stack entry mod 16 = 8).
  { replace (stack entry) with (stack u-pop-8) by lia. rewrite Zminus_mod,(Zminus_mod (stack u) pop),Al,Aligned. reflexivity. }
  assert (State' : active_frame w md os a c s l u).
  { eapply keep_frame_local; [exact Ready|exact State|exact (here _ _ _ _ _ _ _ _ State)|reflexivity|reflexivity|reflexivity|intros p Away; reflexivity]. }
  assert (Heap' : retained_on w md c l u K ro arrays) by (destruct Heap; constructor; eassumption).
  assert (Site : call_at l call) by reflexivity.
  destruct (stub_live LinkedIR.E_boundary w md os a ge c l call pl rc s u ls entry K ro arrays Program Ready Honest Reach (direct_at _ _ Site) State' Member Suffix
    Plan Ctx Framed Chain Count Saved Map (fun p H _ => Bytes p H) ltac:(fold base; lia) Heap' Live Older Back Slots Free) as (Scan & New & Lock & Parents & Linked & All).
  refine (Next ls entry K ro arrays Route Reach (replay_local w md ge c initial l [] Program Ready Replay Loc) Bound Address NZ Sep
    State' Saved SP Base ltac:(lia) Aligned' Map ltac:(intros; apply Bytes; lia) Active Packet Heap' New Slots Scan Lock Child Parents Linked All).
Qed.

(** An imported function and the builtin free both use the fast
    branch of the thunk. The local variadic case uses its other branch. *)
Theorem import_segment {extended} (LocalExit : SelectCall.local_exit result) s u pc f st label lead rest j cs m fuel pl rc d n sig args xs zs addr start exit :
  let res := binding_of rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st [] None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st [] None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st [] None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws (target n sig) in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of d))%list in let last := (resume + List.length moves)%nat in
  SelectRuntime.honest w rt -> SelectLibrary.open_links_for extended OutsideStep w table rt _ a md ge c ->
  amd64_reaches a c pc u ->
  inv w md os a ge c initial pc u -> active_frame w md os a c s initial u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  local_objects f = [] -> home_of (lo_place lo f) rc d -> import_room args = true ->
  mixed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c initial u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  dispatch n args d res -> Abi.call_signature res args = Some sig -> SelectRuntime.fast_object w n = Some (sig,addr) ->
  label_pc (output_lines os) (getter_symbol (name_text n)) = None -> label_pc (output_lines os) (target n sig) = Some start ->
  straight md os start (setup n sig args) -> straight md os (start + List.length (setup n sig args))%nat [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) -> run false initial pc u.
Proof.
  intros res call insts initial l lf ws pop lines resume moves last Honest Link Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth
    Objects Home Room Given Route Sig Object Getter Label Setup Pair Out End Len Here Inside Tail Cut Next.
  refine (transmit_segment LocalExit s u pc f st label lead rest j cs m fuel pl rc d n (target n sig) args xs zs start
    Honest Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth Room Given Label Len Here Inside (proj1 Tail) _).
  intros ls entry K ro arrays links _ Reach Replay Bound Address NZ Sep State' Saved SP Base Range Aligned' Map Bytes Active Packet Heap' New Slots Scan Lock Child Parents Linked All.
  pose proof Inv as [_ _ _ _ _ Back _ _ _].
  refine (thunk_segment l call sig addr start exit resume pl rc d s u ls entry xs zs K ro arrays initial pc Honest Link Inv Reach
    Replay _ Objects eq_refl Route Sig Object Getter Setup Pair Out End Tail Cut Next
    Bound Address Plan Ctx Framed NZ Home eq_refl State' Saved (eq_trans SP Base) _ Aligned' Room _ _ eq_refl Active _ Packet Heap' New Scan Lock Child Parents Linked All).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - change (limit base <= stack entry + 8 + pop <= stack base). lia.
  - unfold backed. now rewrite Map.
  - change (mixed rc s u (view (lo_place lo f) st) (SelectRuntime.home_lower w K m ro u) args xs zs).
    eapply transfer_mixed; [exact Given|]. intros lw cap Root. now apply Root.
  - intros J Small. change (active_demands w md c initial u J ro) in Small.
    change (mixed rc s u (view (lo_place lo f) st) (SelectRuntime.home_lower w J m ro u) args xs zs).
    eapply transfer_mixed; [exact Given|]. intros lw cap Root. now apply Root.
Qed.
End Import.
