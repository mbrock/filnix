(** The caller moves arguments into registers and stack slots before
    it calls the [[thunk]]. We follow those moves and show that the
    collector can still find the pointers saved by older callers. *)

From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64Procedure Amd64Step
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64AllocatedHome
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectStack SelectReturn SelectCall SelectDriver
  SelectInv SelectMoves SelectResult SelectRetained SelectProjection SelectInvoke SelectPacket SelectRoutes
  OpenIR OpenLocated OpenReplay SelectImportRoots SelectImportResult SelectImport SelectImportPacket SelectOutsideCall
  SelectReservation SelectImportSegment SelectStubRoots SelectStubLive SelectOutsideForm SelectWire SelectFreePacket SelectFreeCall SelectImportLane.
From Backend Require Import SelectMixed SelectMixedWire SelectRouting.
From Backend Require SelectRuntime SelectSuspended SelectLocal SelectMixedCaller SelectMap.
From Backend Require Import SelectImportRun SelectTrack SelectTerms.
From Backend Require RootLocalReturn SelectForwardKeep.
From Backend Require ReturnCut RootSaved ProviderRoot RootPush RootProtect RootCarry RootKind RootScan
  RootSegment RootDelivery RootPosition PacketRoot BufferEntry ImageOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Section Import.
From Backend Require BufferedBase BufferedPush BufferedScan BufferedInvoke BufferedOrigin BufferedSegment
  LocalProtect LocalNamedPath Ledger.
Context {OutsideStep : OpenIR.effect} {how : BufferedOrigin.binding}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv)
  (c : function_call).
Let lo := layout_of md.
Context (root : function_call).
Let base := call_machine root.
Let cut := cuts os md.
Section Transfer.
Context {result : FileCall.exit_contract}.
Context (rep : function_call -> lconfig -> nat -> machine -> Prop).
Let via (mode : routing a) := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut rep c.

(** Source locations before the call emit no instructions. We follow
    them in the IR so the thunk receives the roots at the call itself.
    The argument packet still refers to the roots before those steps. *)
Theorem transmit_by (test : BufferedOrigin.buffered c = true) mode (LocalExit : SelectCall.local_exit result) s u pc f st locals label lead rest j cs m fuel pl rc d n symbol args xs zs start :
  let res := binding_of rc d in let call := mkCallSite label res n args rest j in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec label rest j) in let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws symbol in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of d))%list in
  stays_on mode lines -> SelectRuntime.honest w rt -> reaches mode c pc u ->
  BufferedInvoke.indexed (how:=how) w md os a ge root OutsideStep mode c initial pc u -> active_frame w md os a root s initial u -> fuel < 0 -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix lf -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  import_room args = true ->
  mixed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c initial u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  label_pc (output_lines os) symbol = Some start ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> placed_at (output_lines os) resume moves ->
  (forall ls entry K ro arrays, let links := frame_link rc s :: ls in
    reaches mode c start entry -> reached md ge c l -> open_replay LinkedIR.E_boundary md ge c l -> open_reached OutsideStep md ge c l ->
    line_at a (caller_pc entry) = Some resume ->
    frame_link rc s <> 0 -> frame_link rc s <> tls s + 16 -> active_frame w md os a root s l u ->
    suspended md base cs s u ls rc entry entry -> stack entry + 8 + pop = stack u ->
    stack u = get_reg S64 RBP entry - depth rc -> limit base <= stack u <= stack base ->
    stack entry mod 16 = 8 -> mapped entry = mapped u -> (forall p, p < stack entry \/ stack u <= p -> bytes entry p = bytes u p) ->

    SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> active_demands w md c initial u K ro -> packet ws zs entry (stack entry+8) ->
    retained_on w md c l u K ro arrays -> retained_on w md c l entry K ro arrays ->
    SelectMap.mapped_slots w (call_machine c) K m u -> SelectMap.mapped_slots w (call_machine c) K m entry ->
    SelectRuntime.lock_state w (bytes entry) (tls (call_machine c)) = SelectRuntime.released ->
    chain md base (waiting_calls l call) entry entry links ->
    Forall2 (SelectSuspended.caller md rt entry) (waiting_calls l call) links -> callers_linked w base entry entry ->
    (chain md base cs s u ls /\ waiting_all w md K m ro u cs ls /\ SelectRuntime.metadata_kept w (call_machine c) u) -> Forall2 (waiting w md K m ro entry) (waiting_calls l call) links -> via mode (cut start) l start entry) ->
  via mode false initial pc u.
Proof.
  intros res call insts initial l lf ws pop lines resume moves LocalLines Honest Machine Inv State Neg Skip Member Suffix Plan Ctx Framed Depth
    Room Given Label Len Here Inside Tail Next.
  destruct Inv as [[Facts _ _ Program Path Replay Back Anchor _ _ (K & ro & arrays & Heap & Homes & Current & Older & Slots & Free) LocalState _] [Actual _]].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ test Facts Anchor) as Ready.
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (apc & PC & Found).
  pose proof Program as (V & Plain & Reads & Env).
  pose proof State as [(p & q & P & Q & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & Push & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { rename Tail into At. unfold moves,release in At. destruct (pop >? 0),d as [[]| | ]; specialize (At 0%nat _ eq_refl);
      rewrite Nat.add_0_r in At; apply nth_error_Some; congruence. }
  pose proof (SelectLocal.private_bounds md f pl rc s u V Member Plan Ctx Framed Area) as Bounds.
  destruct (current_call w md os a root s f cs Cont) as (parent & Eq & Borrow).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread). fold base in High,SameLimit,SameThread.
  pose proof (BufferedBase.public _ _ _ _ Ready) as G.
  destruct (BufferedBase.limits _ _ _ G) as (LowStack & Separate & _).
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (Less & _ & T & Lim & _). fold base in Less,T,Lim.
  destruct (wire_layout ws) as (_ & _ & Al & Nonneg & _). change (pop mod 16 = 0) in Al. change (0 <= pop) in Nonneg.
  assert (Space : 0 <= pop <= stack_slack - 16).
  { pose proof Room as R. unfold import_room in R. apply Z.leb_le in R. fold pop in R. pose proof (import_alloc_nonnegative args). lia. }
  assert (AccessAll : forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true).
  { intros. apply (BufferedScan.stack_word _ _ _ _ _ G Back); fold base; lia. }
  pose proof (local_locations ge lo [] f st locals cs label lead insts j m fuel Skip) as Loc.
  pose proof (BufferedBase.member _ _ _ G) as Public.
  destruct (SelectForwardKeep.follow_body_member w md ge c initial l K ro u V Plain Reads Env Public Path Loc Current) as [Reach Live].
  pose proof (BufferedInvoke.replay_steps md ge c initial l Program Public Replay Loc) as Again.
  assert (Actual' : open_reached OutsideStep md ge c l).
  { destruct Actual as (z & init0 & fst0 & N & Begin & Steps).
    exists z,init0,fst0. split; [exact N|]. split; [exact Begin|]. eapply rt_trans; [exact Steps|apply lift_run; exact (local_run _ _ _ _ _ Loc)]. }
  pose proof (import_transmit (result:=result) md base a parent ge pc initial l lf (mkPending res None)
    args xs zs (fun lw cap => forall K ro, active_demands w md c initial u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    pl rc u ls off symbol start (local_run _ _ _ _ _ Loc)) as Run.
  cbn zeta in Run. rewrite <- Eq in Run. fold ws pop in Run.
  specialize (Run Chain Plan Ctx Body Area Given Slot Fits Low Bot Pos Access Label Bound Room ltac:(lia) (proj2 Range) Floor
    AccessAll ltac:(lia) Limit ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) Framed NZ Sep).
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment result a root ge lo post lines pc initial u) end.
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  pose proof (direct_resume a pc (SelectMixedCaller.setup rc ws) rc false symbol Here Bound) as Return.
  destruct lines; [unfold resume,SelectCall.continuation in Len; cbn in Len; lia|].
  refine (RootSegment.placed_local (OutsideStep:=OutsideStep) mode c ge lo cut rep _ resume initial _ _ pc initial u
    LocalLines (rt_refl _ _ _) Here (eq_sym Len) Inside (LocalNamedPath.follows_by a ge lo c mode _ _ _ _ _ _ LocalLines Here (eq_sym Len) Machine
      (BufferedSegment.adapter_fragment LocalExit c root a ge lo _ _ _ _ _ apc (BufferedBase.private_root _ _ _ _ Ready) ltac:(now rewrite PC) Outer))).
  intros dst next entry where' _ [(-> & -> & Address & SP & Base & Map & Bytes & [Saved Child] & Packet) Route] To.
  specialize (Route _ To).
  change (label_pc (output_lines os) symbol = Some where') in To. rewrite Label in To. injection To as <-.
  fold pop in SP. assert (Aligned' : stack entry mod 16 = 8).
  { replace (stack entry) with (stack u-pop-8) by lia. rewrite Zminus_mod,(Zminus_mod (stack u) pop),Al,Aligned. reflexivity. }
  assert (After : active_frame w md os a root s l u) by (destruct State; constructor; assumption).
  assert (Retained : retained_on w md c l u K ro arrays) by (destruct Heap; constructor; assumption).
  assert (Locals : local_roots w md c l u K ro) by (destruct Homes; split; assumption).
  assert (Site : call_at l call) by reflexivity.
  destruct (LocalProtect.adapter_stub_live LinkedIR.E_boundary w md os a ge c root l call pl rc s u ls entry K ro arrays Program Ready Honest Reach (direct_at _ _ Site) After Member Suffix
    Plan Ctx Framed Chain Count Saved Map Bytes ltac:(lia) Retained (proj1 Live) Older Back Slots Free) as (Scan & New & Lock & Parents & Linked & Frames & All).
  refine (Next ls entry K ro arrays Route Reach Again Actual' ltac:(rewrite Address; exact Return) NZ Sep
    After Saved SP Base ltac:(lia) Aligned' Map Bytes _ Locals (proj1 Current) Packet Retained New Slots Scan Lock Child Parents Linked Frames All).
  unfold SelectLocalState.live,SelectLocalState.used_to in LocalState. cbn [initial lc_frame lf_at lf_fn SelectLocalState.remaining] in LocalState.
  assert (Strip : SelectLocalPrefix.declarations (lead ++ insts) = SelectLocalPrefix.declarations insts).
  { unfold SelectLocalPrefix.declarations. rewrite flat_map_app. fold (SelectLocalPrefix.declarations lead).
    now rewrite SelectLocalJump.prepared,Skip. }
  rewrite Strip in LocalState. exact LocalState.
Qed.
End Transfer.
End Import.
