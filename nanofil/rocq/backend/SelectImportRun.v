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
  SelectReservation SelectImportSegment SelectStubRoots SelectStubLive SelectOutsideForm SelectWire.
From Backend Require SelectRuntime SelectSuspended SelectStubRun SelectThunkExit SelectSpill SelectTrace SelectLocal SelectTransmit SelectPollPath.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Import.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc)
  (table : imports) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.
Let result := FileCall.result (SelectRuntime.function_lower w).
Let cut := cuts os md.
Let rel := rep os md (inv w md os a ge).
Let run := segment FileCall.owned result a hs ge lo cut rel c.

Lemma thunk_segment l call b sig addr start exit resume pl rc dest parent before ls entry xs zs K ro arrays initial pc :
  let n := site_name call in let args := site_args call in let f := lf_fn (lc_frame l) in
  let pop := import_pop args in let lines := setup n sig args in let fast := (start + List.length lines)%nat in
  let moves := (release pop ++ rfast_result rc Registers (result_slots dest))%list in let last := (resume + List.length moves)%nat in
  let links := frame_link rc parent :: ls in
  SelectRuntime.honest w rt -> SelectImport.links w table rt _ a md ge ->
  inv w md os a ge c initial pc before -> reached md ge c l -> open_replay E_safe md ge c l -> frame_ready l ->
  external_site ge (config_of lo l) call -> table n = Some b -> Abi.call_signature (site_result call) args = Some sig ->
  SelectRuntime.fast_object w n = Some (sig,addr) -> fn_ret (callee b) = Abi.result_ret (site_result call) ->
  map fst (fn_params (callee b)) = map arg_class args -> label_pc (output_lines os) (getter_symbol (name_text n)) = None ->
  straight md os start lines -> straight md os fast [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  straight md os resume moves -> ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) ->
  (resume < List.length (output_lines os))%nat -> caller_pc entry = address_of a resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> frame_link rc parent <> 0 -> result_home (lo_place lo f) rc dest -> site_result call = result_binding rc dest ->
  active_frame w md os a c parent l before -> suspended md base (lc_callers l) parent before ls rc entry entry ->
  stack entry + 8 + pop = get_reg S64 RBP entry - depth rc -> limit base <= stack entry + 8 + pop <= stack base ->
  stack entry mod 16 = 8 -> import_room args = true -> backed c entry ->
  packed rc parent before (view (lo_place lo f) (lf_store (lc_frame l))) (SelectRuntime.home_lower w K (lc_mem l) ro before) args xs zs ->
  Forall (fun word => word_class word = W \/ word_class word = L) (Abi.fast_args args) ->
  (forall r, In r bank -> get_reg S64 (snd r) entry = get_reg S64 (snd r) (place bank zs before)) ->
  overflow_words false entry (skipn 4 zs) -> retained_on w md c l before K ro arrays -> retained_on w md c l entry K ro arrays ->
  SelectRuntime.lock_state w (bytes entry) (tls base) = SelectRuntime.released ->
  chain md base (waiting_calls l call) entry entry links ->
  Forall2 (SelectSuspended.caller md rt entry) (waiting_calls l call) links -> callers_linked w base entry entry ->
  Forall2 (waiting w md K (lc_mem l) ro entry) (waiting_calls l call) links -> run (cut start) l start entry.
Proof.
  intros n args f pop lines fast moves last links Honest [[Lookup _] [Imports _]] Inv Reach Replay Control Site Row Sig Object Ret Params
    Getter [Setup Clear] Pair Label End Tail Cut Next Bound Addr Plan Ctx Framed NZ Home Res State Suspended SP Floor Align Room Map
    Given Types Bank Extra Old Heap Lock Chain Saved Linked All.
  pose proof Inv as [Ready _ _ _ _ Back _ _ Program]. pose proof Program as (V & Plain & Reads & Env).
  destruct (Lookup n b Row) as (Outside & Find & Global & Free & Name & Found & Fixed & Reporter & Check & i & p & Obj & Sym & Local & External).
  rewrite Object in Obj. injection Obj as <- <-.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready (chain_nil md base base)) as Apart.
  assert (Low : 0 <= limit base - stack_slack).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & Low & _) & _)] _].
    unfold base. now rewrite Init. }
  assert (Wide : Forall (fun z => wrap S64 z = z) zs).
  { clear -Given. induction Given; constructor; auto.
    - apply wrap_wider. destruct half; vm_compute; easy.
    - apply wrap_wrap. }
  pose proof (SelectStubRun.setup_run w md a c lo l args n (prefix_name n sig ++ ".fail") sig (prefix_name n sig ++ ".generic")
    (prefix_name n sig) addr zs entry before (lc_mem l) Honest Ready Outside Getter Object (history_at _ _ _ _ _ _ _ _ Heap)
    Thread Limit ltac:(fold base; lia) Types (proj2 (packed_size _ _ _ _ _ _ _ _ Given)) Wide Bank Extra (proj2 Floor) (proj1 Floor) Align Room Low
    ltac:(intros p A B; fold base in A,B; apply (SelectTrace.stack_word _ _ _ _ _ Ready Map); fold base; lia)) as Trace.
  fold lines in Trace.
  assert (Positive : (0 < List.length lines)%nat) by apply Nat.lt_0_succ.
  assert (Run : fragment result a c ge lo (fun dst here u => dst = None /\ here = l /\ run (cut fast) l fast u) lines start l entry).
  { refine (SelectSpill.trace_fragment a c lo l ge start lines entry _ _ ltac:(discriminate) Trace _).
    intros u (_ & _ & _ & Lower & Access & Word & Push & Packet). exists l. split; [apply rt_refl|].
    split; [reflexivity|]. split; [reflexivity|].
    assert (Link : resolved w rt a ge table call b u).
    { unfold resolved. cbn zeta. fold n args. unfold SelectRuntime.word_at in Word. rewrite Word.
      refine (conj Row (conj Find (conj Global (conj Free (conj Name (conj Found (conj Fixed (conj Ret (conj Params _))))))))).
      split; [now exists sig|]. split; [exact Lower|]. split; [exact (proj1 (SelectRuntime.linked_functions _ _ Honest n _ Lower))|].
      auto. }
    set (k := address_of a (S fast)). set (child := push_address u k).
    destruct (Packet k) as (Saves & Size & Al & Map' & Same & TLS & Lim & Spill & Regs). fold child in Saves,Size,Al,Map',Same,TLS,Lim,Spill,Regs.
    pose proof (proj1 (import_inputs _ _ _ _ _ _ _ _ _ Given Params)) as Pos.
    destruct (import_bounds _ _ _ _ _ Room Pos (proj1 Floor) eq_refl Size) as (_ & LowChild & Fits & _).
    destruct (thunk_roots w md rt c l entry child _ _ K ro arrays V Plain Reads Ready Honest Chain Saved Linked Map Heap Lock All
      ltac:(fold base; lia) TLS Map' Same) as (Chain' & Top & Links & Back' & Heap' & Free' & All' & Registered).
    assert (Meta : SelectRuntime.metadata_kept w before child).
    { intros x X. destruct (metadata_at _ _ _ _ _ _ _ _ Heap' x X) as [A B], (metadata_at _ _ _ _ _ _ _ _ Old x X) as [C D].
      now rewrite A,B,C,D. }
    assert (Packed : packed rc parent before (view (lo_place lo f) (lf_store (lc_frame l)))
      (SelectRuntime.home_lower w K (lc_mem l) ro child) args xs zs).
    { clearbody child. clear -Given Meta. induction Given; [constructor|now apply integer|]. apply pointer; try assumption.
      eapply home_change; [eassumption|reflexivity|auto|auto|exact Meta]. }
    destruct (placed_cons _ _ _ _ (proj1 Pair)) as [Here More]. destruct (placed_cons _ _ _ _ More) as [Jump _].
    destruct (outside_call_run w md os a ge table c l call b fast u entry parent before pl rc ls K ro arrays dest xs zs (out n sig) exit resume
      Program Ready Reach Replay Control Site Imports Link Here Jump Label Bound Addr (proj1 Floor) Plan Ctx Framed NZ Home Res State Back
      Suspended SP Saves Size Room Packed Spill Regs Al Back' Lim TLS Heap' Free' Chain' Top All' Links Registered) as (_ & _ & Transfer).
    exact (import_return w md os a ge hs c parent rc dest pop resume l call _ exit fast u initial pc before Inv Tail Cut Next End Label Pair Transfer). }
  rewrite Clear by lia. unfold run.
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rel _ fast l _ lines start l entry
    (rt_refl _ _ _) Setup eq_refl ltac:(intros; apply Clear; unfold fast in *; lia) Run).
  intros dst here u j _ (-> & -> & Done) To. change (j = fast) in To. now subst j.
Qed.

(** The local call pushes a return address but does not create an IR
    frame. We advance over any source locations when the processor
    enters the thunk and stay at the call until it returns. *)
Theorem import_segment s u pc f st label lead rest j cs m fuel pl rc d n sig args xs zs b addr start exit :
  let res := result_binding rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st [] None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st [] None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st [] None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectTransmit.transmit rc false ws (target n sig) in
  let resume := SelectCall.continuation false (pc + List.length (SelectTransmit.setup_lines rc false ws))%nat in
  let moves := (release pop ++ rfast_result rc Registers (result_slots d))%list in let last := (resume + List.length moves)%nat in
  SelectRuntime.honest w rt -> SelectImport.links w table rt _ a md ge ->
  inv w md os a ge c initial pc u -> active_frame w md os a c s initial u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  result_home (lo_place lo f) rc d -> import_room args = true ->
  packed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c initial u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  Forall (fun word => word_class word = W \/ word_class word = L) ws ->
  table n = Some b -> Abi.call_signature res args = Some sig -> SelectRuntime.fast_object w n = Some (sig,addr) ->
  fn_ret (callee b) = Abi.result_ret res -> map fst (fn_params (callee b)) = map arg_class args ->
  label_pc (output_lines os) (getter_symbol (name_text n)) = None -> label_pc (output_lines os) (target n sig) = Some start ->
  straight md os start (setup n sig args) -> straight md os (start + List.length (setup n sig args))%nat [fast_line;ins0 "jmp" [sym (out n sig)]] ->
  label_pc (output_lines os) (out n sig) = Some exit -> straight md os exit SelectThunkExit.epilogue ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> straight md os resume moves ->
  ordinary_cut os md last -> (forall m st, exists y, site os md y (resume_at l call m st) last) -> run false initial pc u.
Proof.
  intros res call insts initial l lf ws pop lines resume moves last Honest Link Inv State Neg Skip Member Suffix Plan Ctx Framed Depth
    Home Room Given Types Row Sig Object Ret Params Getter Label Setup Pair Out End Len Here Inside Tail Cut Next.
  pose proof Inv as [Ready _ _ Path Replay Back _ (K & ro & arrays & Heap & [Active _] & Older & Free) Program].
  pose proof Program as (V & Plain & Reads & Env).
  pose proof State as [(p & q & P & Q & Body) Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (SelectLocal.call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & Push & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { destruct Tail as [At _]. unfold moves,release in At. destruct (pop >? 0),d; specialize (At 0%nat _ eq_refl);
      rewrite Nat.add_0_r in At; apply nth_error_Some; congruence. }
  pose proof (SelectLocal.private_bounds md f pl rc s u V Member Plan Ctx Framed Area) as Bounds.
  destruct (current_call w md os a c s f cs Cont) as (parent & Eq & Borrow).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread). fold base in High,SameLimit,SameThread.
  pose proof (limit_apart _ _ _ _ _ _ _ Ready Chain) as Separate.
  assert (LowStack : 0 <= limit base - stack_slack).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & LowStack & _) & _)] _].
    unfold base. now rewrite Init. }
  assert (Kinds : Forall (fun word => float_class (word_class word) = false) ws).
  { eapply Forall_impl; [|exact Types]. intros word [->| ->]; reflexivity. }
  destruct (reservation_size ws Kinds) as (_ & Al & Nonneg & _). change (pop mod 16 = 0) in Al. change (0 <= pop) in Nonneg.
  assert (Space : 0 <= pop <= stack_slack - 16).
  { pose proof Room as R. unfold import_room in R. apply Z.leb_le in R. fold pop in R. pose proof (import_alloc_nonnegative args). lia. }
  assert (AccessAll : forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true).
  { intros. apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold base; lia. }
  pose proof (local_locations ge lo [] f st [] cs label lead insts j m fuel Skip) as Loc.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u V Plain Reads Env Ready Path Loc Active) as (Prefix & Reach & Live).
  pose proof (import_transmit (functions:=SelectRuntime.function_lower w) md base a parent ge pc initial l lf (mkPending res None)
    args xs zs (fun lw cap => forall K ro, active_demands w md c initial u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    pl rc u ls off (target n sig) start Prefix) as Run.
  cbn zeta in Run. rewrite <- Eq in Run. fold ws pop in Run.
  specialize (Run Chain Plan Ctx Body Area Given Slot Fits Low Bot Pos Access Label Bound Room ltac:(lia) (proj2 Range) Floor
    AccessAll ltac:(lia) Limit ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) Framed NZ Sep).
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment result a c ge lo post lines pc initial u) end.
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply nested_fragment; [exact Chain|exact Borrow|exact Local|exact Run]. }
  destruct lines; [unfold resume,SelectCall.continuation in Len; cbn in Len; lia|].
  refine (placed_continuation FileCall.owned result a hs c ge lo cut rel _ resume initial _ _ pc initial u
    (rt_refl _ _ _) Here (eq_sym Len) Inside Outer).
  intros dst next entry where' _ (-> & -> & Address & SP & Base & Map & Bytes & [Saved Child] & Bank & Extra) To.
  change (label_pc (output_lines os) (target n sig) = Some where') in To. rewrite Label in To. injection To as <-.
  fold pop in SP. assert (Aligned' : stack entry mod 16 = 8).
  { replace (stack entry) with (stack u-pop-8) by lia. rewrite Zminus_mod,(Zminus_mod (stack u) pop),Al,Aligned. reflexivity. }
  assert (State' : active_frame w md os a c s l u).
  { eapply keep_frame_local; [exact Ready|exact State|exact (here _ _ _ _ _ _ _ _ State)|reflexivity|reflexivity|reflexivity|intros p Away; reflexivity]. }
  assert (Heap' : retained_on w md c l u K ro arrays) by (destruct Heap; constructor; eassumption).
  destruct (proj1 (proj1 Link) _ _ Row) as (_ & Find & Global & NotFree & _).
  assert (Site : external_site ge (config_of lo l) call) by (repeat split; assumption).
  destruct (stub_live E_safe w md os a ge c l call pl rc s u ls entry K ro arrays Program Ready Honest Reach Site State' Member Suffix
    Plan Ctx Framed Chain Count Saved Map Bytes ltac:(fold base; lia) Heap' Live Older Free) as (New & Lock & Parents & Linked & All).
  refine (thunk_segment l call b sig addr start exit resume pl rc d s u ls entry xs zs K ro arrays initial pc Honest Link Inv Reach
    (replay_local w md ge c initial l [] Program Ready Replay Loc) _ Site Row Sig Object Ret Params Getter Setup Pair Out End Tail Cut Next
    Bound Address Plan Ctx Framed NZ Home eq_refl State' Saved (eq_trans SP Base) _ Aligned' Room _ _ Types Bank Extra Heap' New Lock Child Parents Linked All).
  - split; [reflexivity|]. split; [reflexivity|]. split; [exact Neg|intros; discriminate].
  - change (limit base <= stack entry + 8 + pop <= stack base). lia.
  - unfold backed. now rewrite Map.
  - change (packed rc s u (view (lo_place lo f) st) (SelectRuntime.home_lower w K m ro u) args xs zs).
    clearbody initial. clear -Given Active. induction Given; [constructor|now apply integer|]. apply pointer; auto.
Qed.
End Import.
