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
From Backend Require DirectReturn LiveReturn Joint DirectManifest NextChoice ImageExtended SelectFramedSafety.
From Backend Require FastRoom ServicePrefix.
From Backend Require SelectIndirectExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A caller that tracks only linked execution can forget the boundary
    check once it has extended its path with the returned step. *)
Lemma ordinary E md ge c l (state : function_call -> lconfig -> nat -> machine -> Prop) :
  open_reached E md ge c l -> forall next, ServicePrefix.edge_by md ge E l next ->
  open_lstep E ge (layout_of md) l next /\ (forall pc v, state c next pc v ->
    SelectTrack.tracking E md ge (fun _ => True) state c next pc v).
Proof.
  intros Path next [Move _].
  assert (Actual : open_lstep E ge (layout_of md) l next).
  { destruct Move as [l next Core|l s xs o m e a b d lf pm ir Lose Site Args [Run _] Bind During Write].
    - now apply located_core.
    - exact (located_import _ _ _ _ _ _ _ _ _ _ _ _ Lose Site Args Run Bind During Write). }
  split; [exact Actual|]. intros pc v State. split; [exact State|]. split; [exact I|].
  eapply SelectTrack.extend_run; [exact Path|now apply rt_step].
Qed.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Call.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> SelectCrossEdge.file.
Variable i : id.
Variable V : @ImageViews.views count.
Variable providers : list (name * id).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable parent : SelectRuntime.footprint.
Let w := ImageViews.active_world V i parent.
Let L := NextChoice.links files (DirectManifest.owner providers).
Variable E : OpenIR.effect.
Hypothesis Erase : LinkedIR.includes E (LinkedIR.E_link_roots extra L).
Context (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (table : imports) (c : function_call).
Context (mode : routing a).
Let result := ReturnCut.result_by (Gimso.ir_runs E) w ge.
Let base := call_machine c.
Let lo := layout_of md.
Let cut := cuts os md.
Let recorded := Lift.recorded (extra:=extra) w L (inv_by w md os a ge true mode).
Variable post : function_call -> lconfig -> nat -> machine -> Prop.
Let rel := rep os md post.
Let carry l := forall next, ServicePrefix.edge_by md ge E l next ->
  open_lstep E ge lo l next /\ (forall pc v, recorded c next pc v -> post c next pc v).

(** The caller uses the same returned memory to recover its saved
    rows, reserve space for later declarations and resume the IR. *)
Lemma cross_by l site b xs zs s u pl rc d symbol p v start initial :
  let f := lf_fn (lc_frame l) in let args := site_args site in let n := site_name site in
  let k := address_of a (S p) in let child := push_address v k in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let pop := import_pop args in
  let moves := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  let last := (S p + List.length moves)%nat in
  files i = SelectCrossEdge.File md (output_lines os) rt a ge table ->
  (forall F thread D, get_reg S64 RSI v = 0 -> SelectContext.continuation F = k ->
    SelectContext.wire F = SelectRep.args_of (callee b) -> limit v <= stack v + pop ->
    limit child <= stack child + 2 * pop + import_alloc args + 40 ->
    SelectFramedSafety.valid_context w F inner -> SelectContext.entered F w inner ->
    SelectCrossMap.provenance w md c F inner -> registered_at w thread inner F D -> exists accept,
    SelectRun.leaves (policy_of mode) (ins0 "call" [sym symbol]) v = true /\
    SelectRun.request (policy_of mode) c p (ins0 "call" [sym symbol]) v accept /\
    forall t, accept t -> exists o last,
      SelectIndirectExit.returned_at F (SelectRuntime.rebind w D) inner k t site o last true /\
      Joint.receipt_by raw V providers E i parent l site xs o last) ->
  SelectRuntime.honest w rt -> inv_by w md os a ge true mode c initial start u ->
  carry l -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  LiveReturn.suspended (extra:=extra) raw V providers i parent c l site xs ->
  SelectInv.balance w true c (lc_frame l) (lc_callers l) (lc_mem l) -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> frame_ready l -> SelectLocalState.live w md c l u ->
  (forall K ro, local_roots w md c initial u K ro -> local_roots w md c l u K ro) ->
  ImageExtended.view_laws files V i ->
  active_frame w md os a c s l u -> call_at l site -> In (IFunc f) md ->
  SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 -> home_of (lo_place lo f) rc d -> site_result site = binding_of rc d ->
  external_site ge (config_of lo l) site -> fn_ret (callee b) = Abi.result_ret (site_result site) ->
  map fst (fn_params (callee b)) = map arg_class args ->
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
  intros f args n k child inner pop moves last Listing Transfer Honest Inv Actual Before Susp Reserve Reach Replay Control Alive Roots Laws State At Member
    Suffix Plan Ctx Framed Depth Home Res Site Ret Params Given Keep Mem Range Phase
    Room (Map & SP & Thread & Bytes & BP & Regs & Zero & Floor & Low & Access & Packet) Bound Line Label Open Tail Done Next.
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
  assert (Budget : limit child <= stack child + 2 * pop + import_alloc args + 40).
  { pose proof (limit_apart _ _ _ _ _ _ _ Ready Child) as ApartTLS.
    assert (Same : limit child = limit v).
    { unfold child,limit. rewrite pushed_tls.
      change (read_at S64 (write_at S64 (bytes v) (wrap S64 (stack v - 8)) k) (tls v) = read_at S64 (bytes v) (tls v)).
      apply read_write_at_apart. change (tls v + 8 <= wrap S64 (stack v - 8) \/ wrap S64 (stack v - 8) + 8 <= tls v).
      rewrite wrap_small by (pose proof (get_reg_range S64 RSP v); unfold stack in *; lia).
      unfold child in ApartTLS,Safe,Limit,High'. rewrite pushed_tls,pushed_stack in ApartTLS by lia.
      rewrite pushed_stack in Safe,High' by lia. lia. }
    pose proof (import_alloc_nonnegative args). fold pop in Floor. unfold child in Same |- *. rewrite pushed_stack by lia. lia. }
  destruct (Transfer F thread D Zero eq_refl eq_refl Floor Budget Context Enter Origin Reg) as (accept & Leave & Offer & Answer).
  rewrite Open. apply as_tree.
  eapply SelectRun.transfer with (accept:=accept); [exact Line| | | |].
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
  - intros t AcceptedAt _. destruct (Answer t AcceptedAt) as (o & m & Delivered & Receipt).
    pose proof (mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
    destruct (LiveReturn.resume (extra:=extra) raw V providers i parent c l site xs o m Susp (conj (conj (Erase _ _ _ _ _ _ (proj1 (proj1 Receipt))) (proj2 (proj1 Receipt))) (proj2 Receipt))) as [Shift Scope].
    destruct Receipt as (Accepted & Paid & _). fold files in Accepted. rewrite Listing in Accepted. cbn [SelectCrossEdge.env] in Accepted.
    pose proof (ExitHistory.returned w (LinkedIR.E_link_roots extra L) _ _ _ _ _ _ _ Before (conj (Erase _ _ _ _ _ _ (proj1 Accepted)) (proj2 Accepted)) Paid) as Trace.
    assert (Pending : local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low z,
      fst (SelectRuntime.local_space w) <= low -> SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) (lc_mem l) z ->
      SelectLocalSpace.room (low,snd (SelectRuntime.local_space w)) m z).
    { intros Has _. apply (FastRoom.pending c w _ _ Paid); [apply (proj1 Laws)|apply (proj2 Laws)];
        exists f; rewrite Listing; auto. }
    pose proof (DirectReturn.returned_with_room (result:=result) (OutsideStep:=LinkedIR.accepted E) w md os a ge c true l site b xs o m v s u pl rc ls K ro arrays d k (S p) t
      Program Ready Reach Replay Control ltac:(discriminate) Alive Pending (fun _ => Scope) (fun _ => Shift) Site Args (conj Accepted (proj2 Accepted)) Plan Ctx Framed Home Res Ret
      Amount State Back Saved Pos Room Child Frames Reserve New (SelectRuntime.linked_origins _ _ Honest) Away Context Delivered) as Return.
    destruct (DirectReturn.resume_by (extra:=extra) (OutsideStep:=E) w md os a ge c L true mode s rc d pop (S p) l site t initial start u m
      (LinkedIR.accepted E) post Inv Reserve Trace Tail Done Next Return
      (fun st Move => let H := Actual _ (ServicePrefix.receipt_by md ge E l (resume_at l site m st) site xs o Move Accepted) in
        conj (proj1 H) (proj2 H last)))
      as (next & Step & Run). exists next. split; [exact Step|]. now apply as_tree.
Qed.
Let accepts l site xs b F D inner k t := SelectCrossProtect.slots_at c t /\ exists o last,
  SelectFramedSafety.delivered_open_with E F (SelectRuntime.rebind w D) (environment b) inner k t o last /\
  Joint.receipt_by raw V providers E i parent l site xs o last.

(** A compiled provider supplies the full execution that produced
    the result. We use its final registers and memory at the return
    address, just as we do for a library routine. *)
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
    SelectRun.request (policy_of mode) c p (ins0 "call" [sym symbol]) v (accepts l site xs b F D inner k)) ->
  SelectRuntime.honest w rt -> inv_by w md os a ge true mode c initial start u ->
  carry l -> ExitHistory.trace w (LinkedIR.E_link_roots extra L) (call_memory c) (lc_mem l) ->
  LiveReturn.suspended (extra:=extra) raw V providers i parent c l site xs ->
  SelectInv.balance w true c (lc_frame l) (lc_callers l) (lc_mem l) -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> frame_ready l -> SelectLocalState.live w md c l u ->
  (forall K ro, local_roots w md c initial u K ro -> local_roots w md c l u K ro) ->
  ImageExtended.view_laws files V i ->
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
  intros f args n k child inner pop moves last Listing Transfer Honest Inv Actual Before Susp Reserve Reach Replay Control Alive Roots Laws State At Member
    Suffix Plan Ctx Framed Depth Home Res Site Row Outside Name Ret Params Sig Entry Impl Given Keep Mem Range Phase
    Room Packet Bound Line Label Open Tail Done Next.
  refine (cross_by l site b xs zs s u pl rc d symbol p v start initial Listing _ Honest Inv Actual Before Susp Reserve Reach Replay Control Alive Roots Laws State At Member
    Suffix Plan Ctx Framed Depth Home Res Site Ret Params Given Keep Mem Range Phase Room Packet Bound Line Label Open Tail Done Next).
  intros F thread D Zero Cont Wire Floor _ Context Enter Origin Reg.
  assert (Ask : FunctionImage.direct_ask w (files i) c site b xs (lc_mem l) p v F thread D symbol).
  { rewrite Listing. split; [exact Row|]. split; [exact Outside|]. split; [exact Name|]. split; [exact Ret|].
    split; [exact Params|]. split; [exists sig; auto|]. split; [exact Line|]. split; [exact Bound|].
    split; [exact Zero|]. split; [exact Cont|]. split; [exact Wire|]. split; [exact Floor|].
    split; [exact Context|]. split; [exact Enter|]. split; [exact Origin|exact Reg]. }
  destruct (Transfer F thread D Ask) as (_ & _ & Leave & Offer).
  exists (accepts l site xs b F D inner k). split; [exact Leave|]. split; [exact Offer|].
  intros t (_ & o & m & Delivery & Receipt). exists o,m. split; [|exact Receipt].
  destruct Delivery as (fr & fuel & ir & K & ro & arrays & _ & _ & _ & _ & _ & _ & _ & _ & _ & Rest).
  now exists K,ro,arrays.
Qed.
End Call.
End PrivateRoots.
