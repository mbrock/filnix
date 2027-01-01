(** A fast call lends the child its stack arguments. When the child
    returns, the caller reclaims those bytes and installs the result
    while the adapter retains its saved registers. *)
From Backend Require BufferedBase BufferedOrigin BufferedInvoke SelectSuspended SelectCrossCaller
  SelectRelease PacketRoot RootDelivery ImageRedirectPacket SelectImportSegment History Ledger
  RootRecovery SelectIndirectExit BufferedSplitProtect BufferedSplitDelivery BufferBody.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectRouting SelectImportLane SelectImportPacket SelectReservation SelectRelease SelectResult.
From Backend Require Import SelectMixed SelectMixedWire SelectPacket SelectWire SelectImportRun.
From Backend Require BufferedHistory BufferedAccess BufferedRegister BufferedFrame FixedSender.
Theorem push_by {how : BufferedOrigin.binding} {E : OpenIR.effect} {result : FileCall.exit_contract} (after : lconfig -> Prop) inv
  w md os {rt} (a : addresses rt (output_lines os)) ge mode c root l site b pl rc s u v pc xs zs dest :
  let f := lf_fn (lc_frame l) in let lo := layout_of md in let args := site_args site in
  let pop := import_pop args in let k := address_of a pc in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let child := call_machine inner in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  program_ok md ge -> BufferedOrigin.source w md c how -> BufferedAccess.setup w md c root ->
  surviving (call_machine c) (call_machine root) -> BufferedRegister.bounded w c -> FixedSender.backed c u ->
  BufferedHistory.history md ge l after -> LocatedMemory.canonical_memory (lc_mem l) ->
  (forall r o m, LinkedIR.accepted E ge site xs (lc_mem l) o m -> History.paid w (lc_mem l) m ->
    (forall x, BufferedFrame.window c root x -> bytes child x = bytes u x) ->
    BufferedSplitDelivery.back_by after (OutsideStep:=E) (result:=result) w md os a ge c root s rc dest pop pc l site r m child ->
    RootDelivery.advance_by (OutsideStep:=E) a c ge lo (cuts os md) (rep os md inv) result mode l pc r) ->
  resident w md c l u -> SelectLocalState.live w md c l u ->
  stack u <= stack (call_machine c) -> honest w rt -> active_frame w md os a root s l u -> SelectInv.frame_ready l ->
  In (IFunc f) md -> SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 ->
  home_of (lo_place lo f) rc dest -> site_result site = binding_of rc dest ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view (lo_place lo f) (lf_store (lc_frame l)))) args = Some xs ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> map fst (fn_params (callee b)) = map arg_class args ->
  mixed rc s u (view (lo_place lo f) (lf_store (lc_frame l))) (fun lw cap => forall K ro,
    active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap) args xs zs -> packet_bytes inner = pop ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 -> ImageRedirectPacket.prepared s u args zs k v ->
  (pc < List.length (output_lines os))%nat ->
  SelectImportSegment.straight md os pc lines -> ordinary_cut os md last ->
  (forall m st, exists y, SelectDriver.site os md y (resume_at l site m st) last) ->
  exists F D thread, outer F = call_machine c /\ continuation F = k /\ wire F = args_of (callee b) /\
    valid_context w F inner /\ registered_at w thread inner F D /\ entered F w inner /\ BufferedOrigin.fast w md c how F inner /\
    forall r o m, LinkedIR.accepted E ge site xs (lc_mem l) o m ->
    History.paid w (lc_mem l) m -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m ->
    balance w true c (lc_frame l) (lc_callers l) m ->
    (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
      SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (local_space w)) m n) ->
    SelectIndirectExit.returned_at F (rebind w D) inner k r site o m true ->
    RootDelivery.advance_by (OutsideStep:=E) a c ge lo (cuts os md) (rep os md inv) result mode l pc r.
Proof.
  intros f lo args pop k inner child lines last Program Source Setup Survive Bounded Back History Canon Finish Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth
    Home Res Site Args Ret Params Given Amount Room Even (Map & SP & Thread & Bytes & BP & Regs & Zero & Floor & Low & Access & Packet) Bound Straight Cut Next.
  destruct Residents as (K & ro & arr & Heap & Homes & [Active _] & Older & Slots & Lock).
  pose proof (BufferedHistory.regions _ _ _ _ History) as Replay.
  destruct (BufferedHistory.source _ _ _ _ History) as (state & Reach & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  fold pop in SP. pose proof (BufferedSplitProtect.protect w md os a ge c root l site b pl rc s u ls K ro arr v k (symbol_name b) xs
    Program Setup Survive Honest Bounded (ex_intro _ state Reach) (direct_at _ _ (proj1 (proj2 Site))) State Alive Homes
    Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock) as Push.
  cbn zeta in Push. unfold inner,SelectImport.invoke in Amount.
  destruct (Push ltac:(now rewrite Amount) ltac:(now rewrite Amount) Map ltac:(now rewrite Amount) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Safe & Page & New & Free & Links & Context & [thread Reg] & Typed & Apart & Meta & Away & Frames & Sent & Strict & Past & Rows & Pages & Live).
  set (base := call_machine c).
  set (links := frame_link rc s :: ls).
  set (F := SelectContext.Context base (BufferedOrigin.lent c) k links (local_projection md (waiting_calls l site) links (lc_mem l) base child) K ro arr (args_of (callee b))).
  set (D := snapshot md (waiting_calls l site) links c inner (registered_frame w) (lent inner) K).
  pose proof Program as (V & Plain & Reads & Env).
  assert (Move : forall J, active_demands w md c l u J ro -> mixed rc s u (view (lo_place lo f) (lf_store (lc_frame l)))
    (SelectRuntime.home_lower w J (lc_mem l) ro child) args xs zs).
  { intros J Demands. eapply transfer_mixed; [exact Given|]. intros lw cap Root.
    eapply home_change; [exact (Root J ro Demands)|reflexivity|auto|auto|auto|exact Meta]. }
  assert (Origin : BufferedOrigin.fast w md c how F inner).
  { split; [|exact (SelectCrossCaller.sources_from_live w F inner _ _ _ _ _ _ (Move _ Live) Params Packet)].
    split; [exact V|]. split.
    { exact Source. }
    split; [reflexivity|].
    split; [reflexivity|]. exact (conj Strict (conj Past (conj Rows Pages))). }
  destruct (chain_bounds _ _ _ _ _ _ Child) as (High' & Limit & TLS).
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & Th & Lim & Head & _).
  rewrite Th in TLS. rewrite Lim in Limit.
  assert (Enter : SelectContext.entered F w inner).
  { pose proof (Move K Active) as Packed.
    pose proof (chain_links _ _ _ _ _ _ Child) as Prefix.
    change (stack child + 8 + packet_bytes inner = stack u) in Pos. change (packet_bytes inner = pop) in Amount; rewrite Amount in Pos.
    change (stack child <= stack (call_machine root)) in High'.
    fold base in Limit,TLS,Safe,Free,Strict. change (limit child = limit base) in Limit. change (tls child = tls base) in TLS.
    change (limit base - stack_slack + 8 <= stack child) in Safe. rewrite <- Limit in Safe.
    change (lock_state w (bytes child) (tls base) = SelectRuntime.released) in Free. rewrite <- TLS in Free.
    split; [now apply saved_address|]. split; [exact Safe|]. split; [exact Align|]. split.
    { exact Page. }
    split.
    { right. intros z Slot. destruct (proj2 (import_inputs _ _ _ _ _ _ _ _ _ Packed Params) z Slot) as [Z Fits].
      change (limit child - stack_slack <= stack child + 8 + 8*z /\ stack child + 16 + 8*z <= stack base).
      fold pop in Fits. unfold base in *. lia. }
    split; [exact Limit|]. split; [exact TLS|]. split; [exact (Z.lt_le_incl _ _ Strict)|]. split; [exact (SelectContext.project_heap _ _ _ _ _ _ _ _ New)|].
    split; [exact Free|]. split.
    { change (linked_prefix child (top_link (call_machine root) (call_machine root)) (top_link child child) links) in Prefix.
      unfold top_link in Prefix,Head. rewrite Th,Head,TLS in Prefix. exact Prefix. }
    split; [exact Typed|]. split; [exact Apart|]. split; [exact Canon|]. split; [exact (proj1 Replay)|].
    split; [exact (proj2 Replay)|]. split; [exact (sent _ _ _ _ _ _ _ _ _ Packed Params)|].
    exact (import_received _ _ _ _ _ _ _ _ _ (Amd64AuditWorld.World child (lc_mem l) ro (fun _ => CNone)) Packed Params Packet). }
  exists F,D,thread. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Context|]. split; [exact Reg|]. split; [exact Enter|]. split; [exact Origin|].
  intros r o m SafeIR Paid Scope Bank Pending Receipt.
  pose proof (BufferedSplitDelivery.returned (result:=result) (OutsideStep:=E) w md os a ge c root after l site b xs o m v s u pl rc ls K ro arr k pc r dest
      Program Setup Links History Control Alive Scope Pending Site Args SafeIR Plan Ctx Framed Home Res Ret Amount State Back
      Saved ltac:(rewrite Amount in Pos;exact Pos) Room Child Frames Bank New (linked_origins _ _ Honest) Away Context Receipt) as BackAt.
  exact (Finish r o m SafeIR Paid Sent BackAt).
Qed.
Theorem push_return {how : BufferedOrigin.binding} {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result)
  w md os {rt} (a : addresses rt (output_lines os)) ge mode c root l site b pl rc s u start v pc xs zs dest initial :
  let f := lf_fn (lc_frame l) in let lo := layout_of md in let args := site_args site in
  let pop := import_pop args in let k := address_of a pc in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let child := call_machine inner in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  BufferedOrigin.buffered c = true -> BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) [] c root initial start u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  resident w md c l u -> SelectLocalState.live w md c l u ->
  stack u <= stack (call_machine c) -> honest w rt -> active_frame w md os a root s l u -> SelectInv.frame_ready l ->
  In (IFunc f) md -> SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 ->
  home_of (lo_place lo f) rc dest -> site_result site = binding_of rc dest ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view (lo_place lo f) (lf_store (lc_frame l)))) args = Some xs ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> map fst (fn_params (callee b)) = map arg_class args ->
  mixed rc s u (view (lo_place lo f) (lf_store (lc_frame l))) (fun lw cap => forall K ro,
    active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap) args xs zs -> packet_bytes inner = pop ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 -> ImageRedirectPacket.prepared s u args zs k v ->
  (pc < List.length (output_lines os))%nat ->
  SelectImportSegment.straight md os pc lines -> ordinary_cut os md last ->
  (forall m st, exists y, SelectDriver.site os md y (resume_at l site m st) last) ->
  exists F D thread, outer F = call_machine c /\ continuation F = k /\ wire F = args_of (callee b) /\
    valid_context w F inner /\ registered_at w thread inner F D /\ entered F w inner /\ BufferedOrigin.fast w md c how F inner /\
    forall r o m, LinkedIR.accepted E ge site xs (lc_mem l) o m ->
    History.paid w (lc_mem l) m -> SelectLibraryLocals.scoped (waiting_calls l site) (lc_mem l) m ->
    balance w true c (lc_frame l) (lc_callers l) m ->
    (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low n, fst (local_space w) <= low ->
      SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) n -> SelectLocalSpace.room (low,snd (local_space w)) m n) ->
    SelectIndirectExit.returned_at F (rebind w D) inner k r site o m true ->
    RootDelivery.advance_by (OutsideStep:=E) a c ge lo (cuts os md) (rep os md (BufferedInvoke.indexed (how:=how) w md os a ge root E mode)) result mode l pc r.
Proof.
  intros f lo args pop k inner child lines last Adapter Inv Actual Account Reach Replay Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth
    Home Res Site Args Ret Params Given Amount Room Even Prepared Bound Straight Cut Next.
  pose proof Inv as [Facts _ _ Program _ _ Back Anchor _ _ _ _ _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.prior _ _ _ _ Setup) as Survive.
  pose proof Program as (V & Plain & Reads & Env).
  pose proof (BufferedBase.public _ _ _ _ Setup) as G.
  assert (Canon : LocatedMemory.canonical_memory (lc_mem l)).
  { destruct (RootRecovery.open_reached_live _ _ _ _ _ V Plain Reads Env (BufferedBase.member _ _ _ G) Reach) as (state & State0 & _ & fr0 & fuel & _ & Steps).
    assert (MemEq : lc_mem l = c_mem state) by (now destruct State0). rewrite MemEq.
    assert (Byte0 : LocatedMemory.canonical_memory (call_memory c)).
    { destruct (BufferedBase.cases _ _ _ G) as [Gen|(h & _ & site0 & xs0 & (_ & _ & _ & Body & _) & _)].
      - exact (PacketRoot.Generic.initial_bytes _ _ _ Gen).
      - exact (BufferBody.memory_ok _ _ _ Body). }
    destruct Env as [_ Env].
    change (LocatedMemory.canonical_memory (c_mem (mkConfig fr0 [] (call_memory c) fuel))) in Byte0.
    clear -Steps Byte0 Env. induction Steps; [|exact Byte0|auto]. destruct H.
    - eapply LocatedMemory.memory_step; eassumption.
    - exact (LinkedIR.bytes_ok _ _ _ _ H1). }
  refine (push_by (result:=result) (how:=how) (E:=E) _ _ w md os a ge mode c root l site b pl rc s u v pc xs zs dest
    Program (proj1 Facts) (BufferedAccess.prepared _ _ _ _ Setup) Survive (BufferedRegister.bounded_entry _ _ _ G) Back
    (BufferedHistory.ordinary _ _ _ _ Program (BufferedBase.member _ _ _ G) Reach Replay) Canon _ Residents Alive Range Honest
    State Control Member Suffix Plan Ctx Framed Depth Home Res Site Args Ret Params Given Amount Room Even Prepared Bound Straight Cut Next).
  intros r o m SafeIR Paid Sent BackAt.
  exact (BufferedSplitDelivery.resume Local w md os a ge c root mode s rc pop pc l site r initial start u m child dest
      Adapter Inv Actual Account Paid Sent Straight Cut Next BackAt).
Qed.
