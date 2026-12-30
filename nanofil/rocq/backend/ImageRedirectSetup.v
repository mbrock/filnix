(** The caller can be nested inside another function in this file.
    We use its own frame to read the arguments, then justify those
    reads in the outer invocation before the call leaves the file. *)
From Stdlib Require Import String List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64Procedure Amd64Step
  Amd64ProcedureLoop Amd64LoopGuard Amd64AuditCompiler Amd64File Amd64StaticUsesLines Amd64AllocatedHome
  Located LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectStack SelectReturn SelectCall SelectDriver
  SelectInv SelectMoves SelectResult SelectRetained SelectProjection SelectInvoke SelectPacket SelectRoutes
  OpenIR OpenLocated OpenReplay SelectImportPacket SelectReservation SelectImportLane.
From Backend Require Import SelectMixed SelectMixedWire SelectRouting.
From Backend Require SelectRuntime SelectTrace SelectLocal SelectMixedCaller SelectPollPath ImageRedirectPacket.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Setup.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (c : function_call).
Let base := call_machine c.
Let lo := layout_of md.
Context {result : FileCall.exit_contract}.
Let cut := cuts os md.
Let routed mode := rep os md (inv_by w md os a ge false mode).
Let via mode := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo cut (routed mode) c.

Theorem setup mode (LocalExit : SelectCall.local_exit result) s u pc f st label lead rest j cs m fuel pl rc d n symbol args xs zs :
  let res := binding_of rc d in
  let body := Call res (Global n) args :: rest in
  let initial := mkLConfig (mkLFrame f st [] None (Exec label (lead ++ body) j)) cs m fuel in
  let l := mkLConfig (mkLFrame f st [] None (Exec label body j)) cs m fuel in
  let ws := Abi.fast_args args in
  let pop := import_pop args in let lines := SelectMixedCaller.invoke rc ws symbol in
  let resume := SelectCall.continuation false (pc + List.length (SelectMixedCaller.setup rc ws))%nat in
  let moves := (release pop ++ rfast_result rc Registers (channels_of d))%list in
  inv_by w md os a ge false mode c initial pc u -> active_frame w md os a c s initial u -> Fuse.prepared_insts lead = [] ->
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
  pose proof (local_locations ge lo [] f st [] cs label lead insts j m fuel Skip) as Loc.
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
End Setup.
