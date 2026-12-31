(** A variadic caller moves its arguments into registers and stack slots
    before a direct call. The private body must leave enough space for
    the return address without disturbing the public adapter. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Backend Require RootSaved ProviderRoot RootPush RootCarry RootKind RootScan RootSegment PacketRoot BufferEntry ImageOrigin RootCut.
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
Section Setup.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Context (root : function_call) (test : PacketRoot.adapter c = true).
Let base := call_machine root.
Let lo := layout_of md.
Context {result : FileCall.exit_contract}.
Let cut := cuts os md.
Variable leaf : function_call -> lconfig -> nat -> machine -> Prop.
Let routed (mode : routing a) := leaf.
Let via mode := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo cut (routed mode) c.

Theorem setup_with_locals mode (LocalExit : SelectCall.local_exit result) s u pc f st locals label lead rest j cs m fuel pl rc d n symbol args xs zs :
  let res := binding_of rc d in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st locals None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st locals None (Exec label body j)) cs m fuel in
  let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws symbol in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  RootCut.current w md os a ge true (RootKind.support w md os a mode) [] c root initial pc u -> active_frame w md os a root s initial u -> Fuse.prepared_insts lead = [] ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  import_room args = true ->
  mixed rc s u (view (lo_place lo f) st) (fun lw cap => forall K ro, active_demands w md c l u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap) args xs zs ->
  resume = (pc + List.length lines)%nat -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cut i = false) -> placed_at (output_lines os) resume moves ->
  (forall p v, resume = S p -> limit (call_machine c) <= stack u <= stack (call_machine c) -> 0 <= pop <= stack_slack - 16 ->
    ImageRedirectPacket.prepared s u args zs (address_of a (S p)) v ->
    (S p < List.length (output_lines os))%nat -> nth_error (output_lines os) p = Some (ins0 "call" [sym symbol]) ->
    cut p = false -> via mode (cut p) l p v) -> via mode false initial pc u.
Proof.
  intros res insts initial l ws pop lines resume moves Inv State Skip Member Plan Ctx Framed Depth Room Given Len Here Inside Tail Next.
  pose proof Inv as [Facts _ _ Program Path Replay Back Anchor _ _ _ _ _].
  pose proof (RootCarry.setup _ _ _ _ _ _ test _ Facts Anchor) as Ready.
  destruct (RootCarry.lookup _ _ _ _ _ _ test _ Anchor) as (apc & PC & Found).
  unfold ImageOrigin.backed, ImageOrigin.lent in Back. rewrite test in Back. change (PacketRoot.backed c u) in Back.
  pose proof Program as (V & Plain & Reads & Env).
  pose proof State as [(p & q & P & Q & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some q) in Q. rewrite Ctx in Q. injection Q as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (RootPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & Push & Apart & NZ & Sep & off & Slot & Fits & Low & Bot & Pos & Access).
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { rename Tail into At. unfold moves,release in At. destruct (pop >? 0),d as [[]| | ]; specialize (At 0%nat _ eq_refl);
      rewrite Nat.add_0_r in At; apply nth_error_Some; congruence. }
  pose proof (SelectLocal.private_bounds md f pl rc s u V Member Plan Ctx Framed Area) as Bounds.
  destruct (current_call w md os a root s f cs Cont) as (parent & Eq & Borrow).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread). fold base in High,SameLimit,SameThread.
  destruct (RootSaved.limits _ _ _ _ Ready) as (LowStack & Separate & _).
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Less.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & T & Lim & _) & _). fold base in Less,T,Lim.
  destruct (wire_layout ws) as (_ & _ & Al & Nonneg & _). change (pop mod 16 = 0) in Al. change (0 <= pop) in Nonneg.
  assert (Space : 0 <= pop <= stack_slack - 16).
  { pose proof Room as R. unfold import_room in R. apply Z.leb_le in R. fold pop in R. pose proof (import_alloc_nonnegative args). lia. }
  assert (AccessAll : forall p, stack u - pop - 8 <= p -> p + 8 <= stack u -> accessible S64 p u = true).
  { intros. apply (RootScan.stack_word _ _ _ _ _ (RootSaved.ready _ _ _ _ Ready) Back); fold base; lia. }
  pose proof (local_locations ge lo [] f st locals cs label lead insts j m fuel Skip) as Loc.
  pose proof (SelectLiveness.local_run _ _ _ _ _ Loc) as Prefix.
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
  match type of Run with fragment _ _ _ _ _ ?post _ _ _ _ => assert (Outer : fragment result a root ge lo post pre pc initial u) end.
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Positive : (pc < point)%nat) by (unfold point,pre,ImageRedirectPacket.prefix; rewrite length_app; cbn [List.length]; lia).
  pose proof (ImageRedirectPacket.local mode rc ws off) as Local. fold pre in Local.
  unfold point in *. destruct pre as [|x pre]; [cbn in Positive; lia|].
  refine (RootSegment.placed_local (OutsideStep:=OutsideStep) mode c ge lo cut (routed mode) _ _ initial _ _ pc initial u Local (rt_refl _ _ _) Placed eq_refl ltac:(intros; apply Inside; lia)
    (RootSegment.adapter_fragment LocalExit c root a ge lo _ _ _ _ _ apc (RootSaved.root _ _ _ _ Ready) ltac:(now rewrite PC) Outer)).
  intros dst here v p _ (-> & -> & Packet) To. cbn [SelectFragment.destination] in To. subst p.
  rewrite At in Bound,Packet. refine (Next _ v At ltac:(lia) Space Packet Bound (proj1 (placed_cons _ _ _ _ Call)) _).
  apply Inside. lia.
Qed.

End Setup.
