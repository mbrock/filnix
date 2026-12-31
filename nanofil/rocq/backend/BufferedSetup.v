(** The adapter has already read the packet when the private prologue
    begins. Its first cut must record both the new frame and the public
    roots that remain live until the adapter returns. *)
From Backend Require BufferedBase BufferedSegment BufferedFrame FixedSender BufferedOrigin
  BufferedInstalled BufferedInitial SelectLocal SelectMapEntry SelectLocalStart SelectLocalInit
  SelectRuntime Amd64EmitListing SelectRetained RootSegment RootEntry OpenIR OpenLocated Ledger
  BufferEntry.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectInstall SelectHomes SelectWire Amd64NativeHeap.
From Backend Require Import SelectIdentity.
From Backend Require Import SelectEndLocals SelectTrack SelectRouting.
From Backend Require Import SelectInvoke SelectCallee SelectDirect SelectReservation SelectImportLane.
From Backend Require Import Amd64Checks Text.
From Backend Require Import SelectFamilies.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Setup.
Context {how : BufferedOrigin.binding}.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let result := BufferedBase.checked OutsideStep w ge.
Let LocalExit := BufferedBase.local OutsideStep w ge.
Let sy := Abi.module_symbols md.
Let lo := layout_of md.
Lemma setup c inner K ro i f pl rc act b bs st v0 start_regs actual :
  let l := entry_state f st b [] (call_memory inner) (-1) in
  force_pieces (module_code_allocated md) = Some os -> program_ok md ge ->
  SelectRuntime.honest w rt -> SelectRuntime.ready w md inner -> FixedSender.ready w md c how ->
  BufferedOrigin.buffered c = true -> BufferedOrigin.fixed_ready w md c how ->
  BufferedBase.anchor w md os a how c inner (call_machine inner) -> BufferedInitial.packet w c inner K ro ->
  call_function inner = f -> call_function c = call_function inner -> call_memory c = call_memory inner ->
  returns_outside a c /\ BufferedBase.support w md os a route c ->
  (exists p, label_pc (output_lines os) (call_label c) = Some p) ->
  In (Item i f pl rc act) (items md) -> listing os i f pl rc ->
  act = (if has_private_entry (entry_plan f pl) then PrivateEntry else Entry) ->
  fn_blocks f = b::bs -> b_phis b = [] -> (no_local_objects f || SelectLocalInit.locals_ok f pl rc) = true ->
  pl_return pl = Plan.Registers -> 0 <= depth rc -> fits_signed S32 (depth rc) = true -> 0 <= stack_words f ->
  free_homes rc (allocated_placement f pl rc) = true -> before_setup rt inner start_regs v0 ->
  compute rc f (symbolic_labels (Amd64EmitListing.allocated_tail f pl rc)) (start_image start_regs) (transfers f pl rc) = Some actual ->
  saved_image rc actual = true -> origin_image f rc actual = true ->
  SelectMapEntry.check_entry_slots rc pl actual (args_of f) = true ->
  parameters actual (allocated_placement f pl rc) (args_of f) (root_registers (bounds (from_plan pl (rc_cx rc)))) = true ->
  st = seed rt inner actual (allocated_placement f pl rc) (args_of f) (bindings f (call_arguments inner)) ->
  SelectLiveness.reached md ge c l -> LocatedReplay.replay md ge c l -> OpenLocated.open_reached OutsideStep md ge c l ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge lo (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge route c) c false l (start os (Item i f pl rc act)) v0.
Proof.
  intros l Built Program Honest Private Facts Adapter Public Anchor Packet F Fn Mem Outside Origin X List BodyEntry
    Blocks Phis Locals Ret Pos Fits Words Free Setup Run Saves ActualOrigin Test Checked Store Path Replay OpenPath.
  set (rep := BufferedBase.either w md os a how OutsideStep ge route c).
  set (cs := @nil (lframe * Semantics.pending)). set (fuel := -1).
  destruct (item_facts _ _ X) as (Index & Plain & P & R & MemberItem).
  cbn [index fn lowered context] in Index,Plain,P,R,MemberItem.
  assert (Member : In (IFunc f) md) by (now apply nth_error_In in Index).
  assert (PublicItem : In (Item i f pl rc Entry) (items md)).
  { apply item_origin. exists i,f,pl,rc. repeat split; try assumption. now left. }
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Ready.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Root.
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (apc & Addr & Lookup0).
  assert (Spec : function_interface sy f = Some (from_plan pl (rc_cx rc))).
  { unfold function_interface,selected_emitter,sy. rewrite P,Ret,Plain,R. reflexivity. }
  assert (Incoming : incoming_frame w md os a inner inner cs fuel).
  { split; [|now left]. split; [contradiction|]. intros _. unfold SelectLocalState.paid_end,SelectRuntime.local_credit,SelectLocalState.cost. cbn [cs SelectLocalState.local_cursor]. lia. }
  destruct (SelectLocal.entry_domain _ _ _ a _ _ _ _ _ _ rc Private Incoming ltac:(intros p _;reflexivity) F R P Spec Pos)
    as (Negative & _ & _ & _ & _ & Align & world & regs & Machine & Stack & _ & Extent & Room & Top & Thread & Mapping & Place).
  rewrite <- F in Stack.
  set (root := SelectRetained.public_root w inner world).
  set (mode := SelectRetained.public_bits w inner).
  pose proof (SelectRetained.public_pair w inner world K ro (eq_sym Machine) (proj1 (proj2 (proj2 Packet)))) as Pair.
  rewrite F in Pair.
  assert (Sent : delivers rt inner (bounds (from_plan pl (rc_cx rc))) root mode).
  { intros loc cap src From Allowed (lw & Word & Rooted).
    rewrite (location_value rt inner world loc src (eq_sym Machine) From) in Word. injection Word as ->. exact Rooted. }
  pose proof (entry_lines f pl rc Ret) as Lines.
  set (x := Item i f pl rc act) in *.
  set (body := setup_lines rc ++ transfers f pl rc).
  assert (Code : emitted x = body).
  { unfold x. rewrite BodyEntry. destruct (has_private_entry _) eqn:H; cbn [emitted fn action lowered context]; now rewrite ?H,Lines. }
  destruct (transfer_lines _ _ _ _ _ _ Run) as (Forms & _ & No).
  assert (NoCall : resumes os md x = []) by (unfold resumes; rewrite Code; apply No).
  assert (Pm : lo_place lo f = allocated_placement f pl rc).
  { change (function_placement (Abi.module_symbols md) f = allocated_placement f pl rc). unfold function_placement. now rewrite P,R. }
  set (bound := CallBounds (depth rc + 8 + 16) regs).
  assert (Moves : forall u, placed_call (SelectRuntime.function_lower w) bound world ->
    opened rc v0 u -> installs rt rc inner (fun v => origin_set rt f rc (call_machine inner) v /\ frame rc (call_machine inner) v /\
      homes (lo_place lo f) rc (call_machine inner) st v /\
      (installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v)) (transfers f pl rc) u).
  { intros u Placed Open. rewrite Store,Pm. rewrite F in Stack.
    refine (install_image rt rc inner f pl actual world u start_regs v0 regs root mode _ _ F (eq_sym Machine) Pos Placed Pair Sent _
      (linked_tail _ _ _ a _ _ _ Built Member Plain P R) Free Run Saves ActualOrigin (origin_address md os a Built x "c" X (or_introl eq_refl)) Checked Setup Open).
    intros k InK. rewrite Machine. destruct (Stack k InK) as (Nonneg & Bound & Granted).
    split; [exact Nonneg|]. split; [exact Bound|]. intros p Inside. exact (proj2 (Granted p Inside)). }
  destruct (prologue (functions:=SelectRuntime.function_lower w) (result:=result) md inner a ge i f pl rc b bs st cs fuel (start os x) (transfers f pl rc)
    bound v0 world (fun v => installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v) Machine Stack Extent Room
    Top Thread Mapping Place P R List Blocks eq_refl Pos Fits (proj1 Setup) Lines Moves)
    as (Label & _ & Steps). rewrite Lines in Steps.
  destruct (first_site os md i f pl rc b bs PublicItem List Blocks) as ([End Begin] & locs & rest & Insts & Empty & Site).
  set (next := at_inst f st (SelectLocalStart.pending f) cs (b_label b) rest (b_jump b) (call_memory inner) (fuel-1)).
  set (lines := body ++ [label (target_name rc b)]).
  set (pre := output_lines (firstn i os) ++ symbol_lines (entry_plan f pl) (rc_cx rc) ++ shim f pl rc).
  assert (Start : start os x = List.length pre).
  { unfold x,pre. rewrite BodyEntry. destruct (has_private_entry _) eqn:H; [reflexivity|].
    unfold shim. rewrite H,app_nil_r. reflexivity. }
  assert (Head : head os i f pl rc = pre ++ body).
  { unfold head,allocated_head,pre,shim,body. rewrite Lines. now rewrite <- !app_assoc. }
  assert (Here : placed_at (output_lines os) (start os x) lines).
  { destruct List as [tail File]. rewrite File,nth_error_app2,Nat.sub_diag in Label by lia.
    destruct (reblocks_lines_acc _ _ [] ++ tail) as [|line more] eqn:E; [discriminate|].
    injection Label as ->. rewrite File,Head, <- app_assoc,Start.
    pose proof (placed_in_piece pre lines more) as H. unfold lines in H. rewrite <- app_assoc in H. exact H. }
  assert (Len : List.length (head os i f pl rc) = (start os x + List.length body)%nat) by (rewrite Head,length_app,Start; reflexivity).
  set (post := fun (last : lconfig) v => last = l /\ mapped v = mapped (call_machine inner) /\
    untouched (call_machine inner) v /\ origin_set rt f rc (call_machine inner) v /\ active md (call_machine inner) l v /\
    (installed_bits mode (lo_place lo f) (call_machine inner) st v /\ agrees rt rc inner actual v) /\ frame_space (SelectRuntime.function_lower w) bound world).
  pose proof (enter ge lo f st b bs cs fuel (call_memory inner) locs rest Negative Blocks Phis Insts Empty) as EntrySteps.
  refine (placed_by route BufferEntry.owned result ge lo (cuts os md) rep c
    (fun dst last v => dst = None /\ last = next /\ exists prev, post prev v) (S (List.length (head os i f pl rc))) l _ lines
    (start os x) l v0 (OpenLocated.lift_run _ _ _ _ _ (rt_refl _ _ _)) Here _ _ _).
  - intros dst last v j Reach [-> [-> (prev & _ & M & Safe & Installed & Active & [Bits Agrees] & Space)]] Dst.
    change (j = S (List.length (head os i f pl rc))) in Dst. subst j.
    subst f.
    destruct (BufferedInstalled.after w md os rt a how c inner K ro pl rc b bs st locs rest actual v world regs
      (proj1 Program) Private Public Ready Packet Fn Mem P R Blocks Insts Empty Locals (SelectRuntime.linked_origins _ _ Honest)
      Pos Fits Words Free Saves Test Machine ltac:(rewrite Machine; exact Room) Align M Safe Installed Active Bits Agrees Space)
      as (Frame & Roots & Live & Intact & Back).
    destruct (RootEntry.paths _ _ _ _ _ _ _ Program (BufferedBase.member _ _ _ (BufferedBase.public _ _ _ _ Ready)) EntrySteps Path Replay OpenPath) as (Path' & Replay' & Open').
    assert (Body : frame_ready next).
    { split; [reflexivity|]. split; [intro Absent; change (local_objects (call_function inner) = []) in Absent;
        unfold next,at_inst,SelectLocalStart.pending; now rewrite Absent|].
      split; [change (fuel-1 < 0); unfold fuel;lia|intros; discriminate]. }
    rewrite End. apply RootSegment.local_leaf. split; [reflexivity|]. split; [now apply Site|]. left. exists inner.
    split; [|split; [exact Open'|rewrite Mem;apply Ledger.start]].
    constructor; try assumption.
    + exact (BufferedFrame.carry _ _ _ _ _ _ _ _ _ Anchor Intact).
    + now intros.
    + left. split; [exact Begin|]. apply running; [exact Body| |exact Begin]. now exists (call_machine inner).
    + unfold balance,next. rewrite <- Mem. intros _ _ lo' n _ _ (P' & A & B & H & Clear). repeat split; auto.
  - unfold lines. rewrite length_app. cbn [List.length]. lia.
  - intros j Range. destruct (Nat.eq_dec j (List.length (head os i f pl rc))) as [->|Ne].
    + eapply prologue_label; [exact Built|exact PublicItem|exact Blocks|rewrite <- BodyEntry; exact NoCall].
    + apply (straight md os Built _ _ X Code NoCall). lia.
  - apply SelectRun.instruction_fragment_lift.
    { eapply Forall_impl with (P:=fun x => match x with Ins op _ _ => op <> "call" | _ => True end).
      { intros [| |op suf args|] H; try exact I. intro state. now apply (ordinary_here route). }
      unfold lines,body. apply Forall_app. split; [|repeat constructor].
      apply Forall_app. split; [repeat constructor; discriminate|eapply local_transfers; exact Run]. }
    apply (BufferedSegment.adapter_fragment LocalExit c inner a ge lo _ _ _ _ _ apc Root ltac:(now rewrite Addr)).
    apply (through_label a inner ge lo post body); [discriminate| | |].
    + unfold body. apply Forall_app. split; [repeat constructor|exact Forms].
    + intros last v [-> _]. exact (local_run _ _ _ _ _ EntrySteps).
    + exact Steps.
Qed.
End Setup.
