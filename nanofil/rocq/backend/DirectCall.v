(** When the linker sends a call into another file, the collector may
    run there. It must still find the caller's pointers. The caller
    registers its frame before the call so the collector can find the
    [[root]] words even when the call skips the local [[thunk]]. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64Procedure Amd64Step
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64AllocatedHome
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectStack SelectReturn SelectCall SelectDriver
  SelectInv SelectMoves SelectResult SelectRetained SelectProjection SelectInvoke SelectPacket SelectRoutes
  OpenIR OpenLocated OpenReplay SelectImportRoots SelectImport SelectImportPacket SelectReservation SelectImportSegment
  SelectStubRoots SelectWire SelectImportLane SelectMixed SelectMixedWire SelectRouting SelectImportRun SelectHomes
  SelectRelease Amd64AuditDecode Amd64AuditEffect SelectImportResult.
From Backend Require SelectRuntime SelectSuspended SelectCrossCaller SelectCrossMap SelectImportEntry SelectFramed SelectContext
  SelectIndirectFrame SelectCrossEdge FunctionImage FileCuts ImagePolicy ImageRoutes SelectRun ImageRedirectPacket ImageRedirectReturn.
From Backend Require SelectTrack ImageViews SelectCrossProtect LinkedRows InitialCaps Marked SelectReserved.
From Backend Require Lift ExitHistory ThroughExit ReturnCut SelectLibraryLocals ViewTransport.
From Backend Require DirectReturn.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Call.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> SelectCrossEdge.file.
Variable i target : id.
Variable V : @ImageViews.views count.
Variable parent : SelectRuntime.footprint.
Let w := ImageViews.active_world V i parent.
Variable L : LinkedIR.links.
Context (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (table : imports) (c : function_call).
Context (mode : routing a).
Let result := ReturnCut.result (extra:=extra) L w ge.
Hypothesis Envs : LinkedRows.environments L.
Hypothesis Space : SelectCrossProtect.stack_space w c.
Let base := call_machine c.
Let lo := layout_of md.
Let cut := cuts os md.
Let E := LinkedIR.E_link_roots extra L.
Let rel := rep os md (SelectTrack.tracking E md ge (fun _ => True) (Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode))).
Let accepts b D inner k t := SelectCrossProtect.slots_at c t /\ exists o last, ReturnCut.result (extra:=extra) L (ImageViews.active_world V target D) (environment b) inner (Returned k) t o last.

Lemma cross l site b xs zs s u pl rc d sig symbol p v start initial :
  let f := lf_fn (lc_frame l) in let args := site_args site in let n := site_name site in
  let k := address_of a (S p) in let child := push_address v k in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let pop := import_pop args in
  let moves := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  let last := (S p + List.length moves)%nat in
  files i = SelectCrossEdge.File md (output_lines os) rt a ge table ->
  (forall F thread D, FunctionImage.direct_ask w (files i) c site b xs (lc_mem l) p v F thread D symbol ->
    L ge n = Some (environment b,callee b) /\ find_fn (environment b) n = Some (Semantics.Defined (callee b)) /\
    SelectRun.leaves (policy_of mode) (ins0 "call" [sym symbol]) v = true /\
    SelectRun.request (policy_of mode) c p (ins0 "call" [sym symbol]) v (accepts b D inner k)) ->
  SelectRuntime.honest w rt -> inv_by w md os a ge true mode c initial start u ->
  open_reached E md ge c l -> ExitHistory.trace w E (call_memory c) (lc_mem l) ->
  local_objects f = [] ->
  Forall (fun p => local_objects (lf_fn (fst p)) = [] /\ lf_locals (fst p) = []) (lc_callers l) ->
  SelectInv.balance w true c (lc_frame l) (lc_callers l) (lc_mem l) -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> frame_ready l -> SelectLocalState.live w md c l u ->
  (forall K ro, local_roots w md c initial u K ro -> local_roots w md c l u K ro) ->
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) = []) ->
  active_frame w md os a c s l u -> call_at l site -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> home_of (lo_place lo f) rc d -> site_result site = binding_of rc d ->
  external_site ge (config_of lo l) site -> table n = Some b -> SelectRuntime.outside_name md n ->
  fn_name (callee b) = n -> fn_ret (callee b) = Abi.result_ret (site_result site) ->
  map fst (fn_params (callee b)) = map arg_class args -> Abi.call_signature (site_result site) args = Some sig ->
  symbol = entry_symbol (SigNumber sig) (name_text n) -> symbol_name b = impl_symbol sig (name_text n) ->
  mixed rc s u (view (lo_place lo f) (lf_store (lc_frame l))) (fun lw cap => forall K ro,
    active_demands w md c l u K ro -> SelectRuntime.home_lower w K (lc_mem l) ro u lw cap) args xs zs ->
  (forall K ro, active_demands w md c initial u K ro -> active_demands w md c l u K ro) ->
  lc_mem initial = lc_mem l -> stack u <= stack base ->
  (forall K ro, caller_demands w md c initial u K ro -> caller_demands w md c l u K ro) ->
  0 <= pop <= stack_slack - 16 -> ImageRedirectPacket.prepared s u args zs k v ->
  (S p < List.length (output_lines os))%nat -> nth_error (output_lines os) p = Some (ins0 "call" [sym symbol]) ->
  label_pc (output_lines os) symbol <> None -> cut p = false ->
  straight md os (S p) moves -> ordinary_cut os md last ->
  (forall m st, exists y, SelectDriver.site os md y (resume_at l site m st) last) ->
  run_by mode (OutsideStep:=E) FileCall.owned result ge lo cut rel c (cut p) l p v.
Proof.
  intros f args n k child inner pop moves last Listing Transfer Honest Inv Actual Before Objects Old Reserve Reach Replay Control Alive Roots NoDecl State At Member
    Suffix Plan Ctx Framed Depth Home Res Site Row Outside Name Ret Params Sig Entry Impl Given Keep Mem Range Phase
    Room (Map & SP & Thread & Bytes & BP & Regs & Zero & Floor & Low & Access & Packet) Bound Line Label Open Tail Done Next.
  unfold rel. refine (SelectTrack.track_by a mode ge _ _ _ _ _ _ _ result result (fun _ _ _ _ _ h => h) _ I Actual).
  pose proof Inv as [Ready _ _ _ _ Back _ (K & ro & arrays & Heap & Local & [Active _] & Older & Slots & Lock) Program].
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  pose proof (proj1 (proj2 (proj2 (wire_layout (Abi.fast_args args))))) as Even.
  assert (Amount : packet_bytes inner = pop).
  { change (reservation (Abi.fast_params (fn_params (callee b))) = reservation (Abi.fast_args args)).
    unfold reservation,typed_locations. now rewrite (mixed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Prior : retained_on w md c l u K ro arrays).
  { destruct Heap. constructor; rewrite <- ?Mem; eassumption. }
  rewrite Mem in Slots.
  destruct (SelectIndirectFrame.protect w md os a ge c l site b pl rc s u ls K ro arrays v k (symbol_name b) xs true
    Program Ready Honest Reach (direct_at _ _ At) State Alive
    (Roots _ _ Local) Member Suffix Plan Ctx Framed Depth Chain Count Prior (Keep K ro Active)
    (Phase _ _ Older) Back Slots Lock ltac:(rewrite <- Amount in Room; exact Room) ltac:(change (packet_bytes inner mod 16 = 0); now rewrite Amount)
    Map ltac:(change (stack v + packet_bytes inner = stack u); now rewrite Amount) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Safe & Page & New & Free & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Strict & Past & Rows & Pages & Frames & _ & Live).
  fold child in Saved,Child,Pos,Align,Safe,Page,New,Free,Context,Reg,Typed,Meta,Away,Live.
  change (stack child + 8 + packet_bytes inner = stack u) in Pos. rewrite Amount in Pos.
  set (links := frame_link rc s :: ls).
  set (F := SelectImportEntry.import_context md c l site b k child links K ro arrays).
  set (D := snapshot md (waiting_calls l site) links c inner (SelectRuntime.registered_frame w) (lent inner) K).
  assert (Move : forall J, active_demands w md c l u J ro -> mixed rc s u (view (lo_place lo f) (lf_store (lc_frame l)))
    (SelectRuntime.home_lower w J (lc_mem l) ro child) args xs zs).
  { intros J Demands. eapply transfer_mixed; [exact Given|]. intros lw cap Root.
    eapply home_change; [exact (Root J ro Demands)|reflexivity|auto|auto|auto|exact Meta]. }
  assert (Origin : SelectCrossMap.provenance w md c F inner).
  { split; [exact (proj1 Program)|]. split; [exact Ready|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Strict|]. split; [exact Past|]. split; [exact Rows|]. split; [exact Pages|].
    exact (SelectCrossCaller.sources_from_live w F inner _ _ _ _ _ _ (Move _ Live) Params Packet). }
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & _).
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High' & Limit & TLS).
  assert (Enter : SelectContext.entered F w inner).
  { pose proof (Move K (Keep K ro Active)) as Packed.
    pose proof (chain_links _ _ _ _ _ _ Child) as Prefix.
    replace (top_link child child) with (top_link base child) in Prefix by (unfold top_link; now rewrite TLS).
    fold base in Limit,TLS,High',Safe,Free. rewrite <- Limit in Safe. rewrite <- TLS in Free.
    split; [now apply saved_address|]. split; [exact Safe|]. split; [exact Align|]. split; [exact Page|]. split.
    { right. intros z Slot. destruct (proj2 (import_inputs _ _ _ _ _ _ _ _ _ Packed Params) z Slot) as [Z Fits].
      change (limit child - stack_slack <= stack child + 8 + 8*z /\ stack child + 16 + 8*z <= stack base).
      fold pop in Fits. lia. }
    split; [exact Limit|]. split; [exact TLS|]. split; [exact High'|]. split; [exact (SelectContext.project_heap _ _ _ _ _ _ _ _ New)|].
    split; [exact Free|]. split; [exact Prefix|]. split; [exact Typed|]. split; [exact Apart|].
    split; [exact (SelectImportEntry.open_bytes _ _ _ _ _ Program Ready Reach)|]. split; [exact (proj1 Replay)|].
    split; [exact (proj1 (proj2 Replay))|]. split; [exact (sent _ _ _ _ _ _ _ _ _ Packed Params)|].
    exact (import_received _ _ _ _ _ _ _ _ _ (Amd64AuditWorld.World child (lc_mem l) ro (fun _ => CNone)) Packed Params Packet). }
  assert (Ask : FunctionImage.direct_ask w (files i) c site b xs (lc_mem l) p v F thread D symbol).
  { rewrite Listing. split; [exact Row|]. split; [exact Outside|]. split; [exact Name|]. split; [exact Ret|].
    split; [exact Params|]. split; [exists sig; auto|]. split; [exact Line|]. split; [exact Bound|].
    split; [exact Zero|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Floor|].
    split; [exact Context|]. split; [exact Enter|]. split; [exact Origin|exact Reg]. }
  destruct (Transfer F thread D Ask) as (Link & FoundFn & Leave & Offer).
  rewrite Open. apply as_tree.
  eapply SelectRun.transfer with (accept:=accepts b D inner k); [exact Line| | | |].
  - destruct (label_pc (output_lines os) symbol) as [dst|] eqn:Found; [|contradiction].
    change (local_call (output_lines os) (Ins "call" None [sym symbol]) = Some dst) in Found.
    exists (Direct dst). split; [unfold file_decode; now rewrite Found|].
    intros x z r Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack v-8),8,Write) = Some (x,z,r)) in Touch.
    pose proof (get_reg_range S64 RSP v) as Span. fold (stack v) in Span. rewrite wrap_small in Touch by lia.
    injection Touch as <- <- <-. left. left. fold base in Safe,High' |- *.
    unfold child in Safe,High'. rewrite pushed_stack in Safe,High' by lia. intuition lia.
  - exact Leave.
  - exact Offer.
  - intros t (Overflow & o & final & slots & Clean & Book) _.
    pose proof (mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
    assert (Moved : SelectFileExit.cleanup_result E (SelectRuntime.rebind w D) (environment b) slots inner (Returned k) t o final).
    { destruct Clean as [Base Done0]. split; [exact Base|]. intros j Eq.
      destruct (Done0 _ Eq) as (z & Delivery & Rest). exists z.
      exact (conj (ViewTransport.transport V D target i E _ _ _ _ _ _ Delivery) Rest). }
    destruct (ThroughExit.through (extra:=extra) L w md c inner F thread D ge (environment b) site k t o final slots (call_memory c)
      Envs Link Name FoundFn Ret Params (ex_intro _ sig Sig) Ready Space Overflow eq_refl eq_refl Context Enter Past Reg Before (Book k eq_refl) Moved)
      as (m & Delivered & Accepted & Paid & Trace).
    assert (Scoped : SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m).
    { intros z size SavedRow. exfalso. refine (no_saved _ _ z SavedRow).
      constructor; [exact (conj Objects (proj1 (proj2 Control) Objects))|exact Old]. }
    assert (LocalRows:SelectReserved.local_rows w (lc_mem l) (lf_locals (lc_frame l) ++ flat_map (fun p => lf_locals (fst p)) (lc_callers l))).
    { rewrite (proj1 (proj2 Control) Objects). intros z H. apply in_map_iff in H as ([x opt] & _ & Hit).
      apply in_flat_map in Hit as (pair & InP & Hit). apply Forall_forall with (x:=pair) in Old; [|exact InP].
      rewrite (proj2 Old) in Hit. contradiction. }
    pose proof (DirectReturn.delivered (result:=result) (OutsideStep:=E) w md os a ge c true l site b xs o m v s u pl rc ls K ro arrays d k (S p) t
      Program Ready Reach Replay Control ltac:(discriminate) Alive NoDecl (fun _ => Scoped) (fun _ => proj2 Paid c _ LocalRows Reserve) Site Args Accepted Plan Ctx Framed Home Res Ret
      Amount State Back Saved Pos Room Child Frames Reserve New (SelectRuntime.linked_origins _ _ Honest) Away Context Delivered) as Return.
    destruct (DirectReturn.resume (extra:=extra) w md os a ge c L true mode s rc d pop (S p) l site t initial start u m Inv Reserve Trace Tail Done Next Return)
      as (next & Step & Run). exists next. split; [exact Step|]. now apply as_tree.
Qed.
End Call.

(** The caller can be nested inside another function in this file.
    We use its own frame to read the arguments, then justify those
    reads in the outer invocation before the call leaves the file. *)
From Backend Require SelectRuntime SelectTrace SelectLocal SelectMixedCaller SelectPollPath ImageRedirectPacket.

Section Setup.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.
Context {result : FileCall.exit_contract}.
Let cut := cuts os md.
Variable leaf : function_call -> lconfig -> nat -> machine -> Prop.
Let routed (mode : routing a) := leaf.
Let via mode := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (routed mode) c.

Theorem setup_with_locals mode (LocalExit : SelectCall.local_exit result) s u pc f st locals label lead rest j cs m fuel pl rc d n symbol args xs zs :
  let res := binding_of rc d in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws symbol in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  inv_by w md os a ge true mode c initial pc u -> active_frame w md os a c s initial u -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  import_room args = true ->
  mixed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c l u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> placed_at (output_lines os) resume moves ->
  (forall p v, resume = S p -> stack u <= stack base -> 0 <= pop <= stack_slack - 16 ->
    ImageRedirectPacket.prepared s u args zs (address_of a (S p)) v ->
    (S p < List.length (output_lines os))%nat -> nth_error (output_lines os) p = Some (ins0 "call" [sym symbol]) ->
    cut p = false -> via mode (cut p) l p v) -> via mode false initial pc u.
Proof.
  intros res insts initial l ws pop lines resume moves Inv State Skip Member Plan Ctx Framed Depth Room Given Len Here Inside Tail Next.
  pose proof Inv as [Ready _ _ Path Replay Back _ (K & ro & arrays & Heap & _ & [Active _] & Older & Slots & Free) Program].
  pose proof Program as (V & Plain & Reads & Env).
  pose proof State as [(p & q & P & Q & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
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
  pose proof (local_locations ge lo [] f st locals cs label lead insts j m fuel Skip) as Loc.
  destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u V Plain Reads Env Ready Path Loc Active) as (Prefix & Reach & Live).
  unfold lines in Len,Here. rewrite (ImageRedirectPacket.split_call rc ws off symbol Slot) in Len,Here.
  set (pre := ImageRedirectPacket.prefix rc ws off) in *.
  set (point := (pc + List.length pre)%nat).
  assert (At : resume = S point) by (rewrite Len,length_app; unfold point; cbn [List.length]; lia).
  destruct (placed_split _ _ _ _ Here) as [Placed Call].
  pose proof (ImageRedirectPacket.send (result:=result) a parent ge lo pc initial l args xs zs
    (fun lw cap => forall K ro, active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    rc u (view (lo_place lo f) st) off (address_of a resume)
    Prefix) as Run.
  cbn zeta in Run. rewrite <- Eq in Run. fold ws pop in Run.
  specialize (Run Frame Area Given Slot Fits Low Bot Pos Access Space ltac:(lia) (proj2 Range) Floor AccessAll ltac:(lia) Limit
    ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds)).
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment result a c ge lo post pre pc initial u) end.
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Positive : (pc < point)%nat) by (unfold point,pre,ImageRedirectPacket.prefix; rewrite length_app; cbn [List.length]; lia).
  pose proof (ImageRedirectPacket.local mode rc ws off) as Local. fold pre in Local.
  unfold point in *. destruct pre as [|x pre]; [cbn in Positive; lia|].
  refine (placed_local mode c ge lo cut (routed mode) _ _ initial _ _ pc initial u Local (rt_refl _ _ _) Placed eq_refl ltac:(intros; apply Inside; lia) Outer).
  intros dst here v p _ (-> & -> & Packet) To. cbn [SelectFragment.destination] in To. subst p.
  rewrite At in Bound,Packet. refine (Next _ v At ltac:(lia) Space Packet Bound (proj1 (placed_cons _ _ _ _ Call)) _).
  apply Inside. lia.
Qed.

(** When the caller owns no local objects, the same argument moves
    start and finish with an empty list. *)
Theorem setup mode (LocalExit : SelectCall.local_exit result) s u pc f st label lead rest j cs m fuel pl rc d n symbol args xs zs :
  let res := binding_of rc d in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st [] None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st [] None (Exec label body j)) cs m fuel in
  let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws symbol in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  inv_by w md os a ge true mode c initial pc u -> active_frame w md os a c s initial u -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  import_room args = true ->
  mixed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c l u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> placed_at (output_lines os) resume moves ->
  (forall p v, resume = S p -> stack u <= stack base -> 0 <= pop <= stack_slack - 16 ->
    ImageRedirectPacket.prepared s u args zs (address_of a (S p)) v ->
    (S p < List.length (output_lines os))%nat -> nth_error (output_lines os) p = Some (ins0 "call" [sym symbol]) ->
    cut p = false -> via mode (cut p) l p v) -> via mode false initial pc u.
Proof.
  exact (setup_with_locals mode LocalExit s u pc f st [] label lead rest j cs m fuel pl rc d n symbol args xs zs).
Qed.
End Setup.
End PrivateRoots.
