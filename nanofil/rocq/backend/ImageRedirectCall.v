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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Call.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable files : id -> SelectCrossEdge.file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable i : id.
Variable L : LinkedIR.links.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (table : imports) (c : function_call).
Context {result : FileCall.exit_contract} (mode : routing a).
Let base := call_machine c.
Let lo := layout_of md.
Let cut := cuts os md.
Let rel := rep os md (inv_by w md os a ge false mode).
Let E := LinkedIR.E_link L.

Lemma cross l site b xs zs s u pl rc d sig symbol j q p v start initial :
  let f := lf_fn (lc_frame l) in let args := site_args site in let n := site_name site in
  let k := address_of a (S p) in let child := push_address v k in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let pop := import_pop args in
  let moves := (release pop ++ rfast_result rc Plan.Registers (channels_of d))%list in
  let last := (S p + List.length moves)%nat in
  files i = SelectCrossEdge.File md (output_lines os) rt a ge table ->
  policy_of mode = ImagePolicy.policy files locate units relocate w L i ->
  FunctionImage.image_linked files locate units relocate -> FunctionImage.overrides files units i symbol j q ->
  SelectRuntime.honest w rt -> inv_by w md os a ge false mode c initial start u ->
  SelectInv.balance w false c (lc_frame l) (lc_callers l) (lc_mem l) -> open_reached LinkedIR.E_boundary md ge c l ->
  open_replay LinkedIR.E_boundary md ge c l -> frame_ready l -> local_objects f = [] ->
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
  intros f args n k child inner pop moves last Listing Policy Link Over Honest Inv Reserve Reach Replay Control Objects State At Member
    Suffix Plan Ctx Framed Depth Home Res Site Row Outside Name Ret Params Sig Entry Impl Given Keep Mem Range Phase
    Room (Map & SP & Thread & Bytes & BP & Regs & Zero & Floor & Low & Access & Packet) Bound Line Label Open Tail Done Next.
  pose proof Inv as [Ready _ _ _ _ Back _ (K & ro & arrays & Heap & _ & [Active _] & Older & Slots & Lock) Program].
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  pose proof (proj1 (proj2 (proj2 (wire_layout (Abi.fast_args args))))) as Even.
  assert (Amount : packet_bytes inner = pop).
  { change (reservation (Abi.fast_params (fn_params (callee b))) = reservation (Abi.fast_args args)).
    unfold reservation,typed_locations. now rewrite (mixed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Prior : retained_on w md c l u K ro arrays).
  { destruct Heap. constructor; rewrite <- ?Mem; eassumption. }
  rewrite Mem in Slots.
  destruct (SelectIndirectFrame.protect w md os a ge c l site b pl rc s u ls K ro arrays v k (symbol_name b) xs true
    Program Ready Honest Reach (direct_at _ _ At) State (fun Has => False_rect _ (Has Objects))
    (empty_locals _ _ _ _ _ _ _ Objects) Member Suffix Plan Ctx Framed Depth Chain Count Prior (Keep K ro Active)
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
    eapply home_change; [exact (Root J ro Demands)|reflexivity|auto|auto|exact Meta]. }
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
  rewrite Open. apply as_tree. rewrite Policy.
  eapply SelectRun.transfer with (accept:=ImagePolicy.delivery files w L i p v site b xs (lc_mem l) F D); [exact Line| | | |].
  - destruct (label_pc (output_lines os) symbol) as [dst|] eqn:Found; [|contradiction].
    change (local_call (output_lines os) (Ins "call" None [sym symbol]) = Some dst) in Found.
    exists (Direct dst). split; [unfold file_decode; now rewrite Found|].
    intros x z r Touch. rewrite file_attempted_direct in Touch.
    change (Some (wrap S64 (stack v-8),8,Write) = Some (x,z,r)) in Touch.
    pose proof (get_reg_range S64 RSP v) as Span. fold (stack v) in Span. rewrite wrap_small in Touch by lia.
    injection Touch as <- <- <-. left. left. fold base in Safe,High' |- *.
    unfold child in Safe,High'. rewrite pushed_stack in Safe,High' by lia. intuition lia.
  - change (ImagePolicy.leaves files locate relocate i (ins0 "call" [sym symbol]) v = true).
    unfold ImagePolicy.leaves. rewrite (ImageRoutes.redirect files locate units relocate i Link (ins0 "call" [sym symbol]) v symbol j q eq_refl Over). reflexivity.
  - split; [unfold FileCuts.pushable; rewrite Listing; exact (conj Bound (conj Low Access))|].
    exact (ImagePolicy.public_call files locate units relocate w L i c p v symbol j q site b xs (lc_mem l) F thread D Over Ask).
  - intros t Delivery _. unfold ImagePolicy.delivery in Delivery. rewrite Listing in Delivery.
    destruct Delivery as (o & m & Delivered & Accepted).
    pose proof (ImageRedirectReturn.delivered (result:=result) w md os a ge c l site b xs o m v s u pl rc ls K ro arrays d k (S p) t
      Program Ready Reach Replay Control Objects Site (mixed_values _ _ _ _ _ _ _ _ ge Given) Accepted Plan Ctx Framed Home Res Ret
      Amount State Back Saved Pos Room Child Frames Reserve New (SelectRuntime.linked_origins _ _ Honest) Away Context Delivered) as Return.
    destruct (ImageRedirectReturn.resume w md os a ge c mode s rc d pop (S p) l site t initial start u Inv Reserve Objects Tail Done Next Return)
      as (next & Step & Run). exists next. split; [exact Step|]. rewrite <- Policy. now apply as_tree.
Qed.
End Call.
