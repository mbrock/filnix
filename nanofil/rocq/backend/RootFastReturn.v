(** A fast call lends the child its stack arguments. When the child
    returns, the caller reclaims those bytes and installs the result
    while the adapter retains its saved registers. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Machine Amd64Memory Amd64Flow
  Amd64File Amd64Procedure Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso
  SelectRep SelectStack SelectCall SelectDriver SelectRuntime SelectRetained SelectLiveness SelectEntry SelectInv
  SelectLocal SelectFramed SelectProjection SelectContext SelectFramedSafety OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectStubLive SelectIndirectLink.
From Backend Require SelectSuspended SelectCrossCaller SelectCrossMap SelectMapOrigin SelectRelease SelectHomes.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require RootProtect RootSaved PacketRoot ProviderRoot ImageOrigin RootTrace RootScan ColdOrigin RootPush.
From Backend Require Import SelectRouting SelectImportLane SelectImportPacket SelectReservation SelectRelease SelectResult.
From Backend Require RootKind RootCarry RootProtect RootDelivery ImageRedirectPacket SelectImportSegment History.
Theorem push_return {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result)
  w md os {rt} (a : addresses rt (output_lines os)) ge mode c root l site b pl rc s u start v pc xs zs channel :
  let f := lf_fn (lc_frame l) in let lo := layout_of md in let args := site_args site in
  let pop := import_pop args in let k := address_of a pc in let dest := General channel in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let child := call_machine inner in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  forall test : PacketRoot.adapter c = true, RootDelivery.indexed w md os a ge root E mode c l start u ->
  honest w rt -> active_frame w md os a root s l u -> SelectInv.frame_ready l -> local_objects f = [] ->
  In (IFunc f) md -> SelectSuspended.call_suffix (resume_frame_at site (lc_frame l) (lf_store (lc_frame l))) ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> depth rc mod 16 = 0 ->
  home_of (lo_place lo f) rc dest -> site_result site = binding_of rc dest ->
  external_site ge (config_of lo l) site ->
  map_option (arg_x ge (view (lo_place lo f) (lf_store (lc_frame l)))) args = Some xs ->
  fn_ret (callee b) = Abi.result_ret (site_result site) -> packet_bytes inner = pop ->
  0 <= pop <= stack_slack - 16 -> pop mod 16 = 0 -> ImageRedirectPacket.prepared s u args zs k v ->
  SelectImportSegment.straight md os pc lines -> ordinary_cut os md last ->
  (forall m st, exists y, SelectDriver.site os md y (resume_at l site m st) last) ->
  exists F D thread, outer F = call_machine c /\ loan F = ImageOrigin.lent c /\
    valid_context w F inner /\ registered_at w thread inner F D /\
    (forall x, RootSaved.window c root x -> bytes child x = bytes u x) /\
    forall r o m, LinkedIR.accepted E ge site xs (lc_mem l) o m ->
    History.paid w (lc_mem l) m -> delivered_open_with E F (rebind w D) (environment b) inner k r o m ->
    exists next, open_lreachable E ge lo l next /\
      RootDelivery.calls E w md os a mode ge c result (RootKind.Adapter root test) (cuts os md pc) next pc r.
Proof.
  intros f lo args pop k dest inner child lines last Adapter Inv Honest State Control Empty Member Suffix Plan Ctx Framed Depth
    Home Res Site Args Ret Amount Room Even (Map & SP & Thread & Bytes & BP & Regs & _) Straight Cut Next.
  pose proof (proj1 Inv) as [Facts _ _ Program Reach Replay Back Anchor _ _ (K & ro & arr & Heap & _ & [Active _] & Older & Slots & Lock) _ Bank].
  pose proof (RootCarry.setup _ _ _ _ _ _ Adapter _ Facts Anchor) as Setup.
  unfold RootKind.anchor in Anchor. rewrite Adapter in Anchor.
  destruct Anchor as (plan & id & apc & _ & _ & _ & _ & _ & _ & _ & _ & _ & Survive & _).
  unfold ImageOrigin.backed,ImageOrigin.lent in Back. rewrite Adapter in Back.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  fold pop in SP. pose proof (RootProtect.protect w md os a ge c root l site b pl rc s u ls K ro arr v k (symbol_name b) xs
    Program Setup Survive Honest Reach (direct_at _ _ (proj1 (proj2 Site))) State (proj1 Bank) Empty
    (proj1 (proj2 Control) Empty) Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock) as Push.
  cbn zeta in Push. unfold inner,SelectImport.invoke in Amount.
  destruct (Push ltac:(now rewrite Amount) ltac:(now rewrite Amount) Map ltac:(now rewrite Amount) Thread Bytes BP Regs)
    as (Saved & Child & Pos & _ & _ & _ & New & _ & Links & Context & [thread Reg] & _ & _ & _ & Away & Frames & Sent).
  refine (ex_intro _ _ (ex_intro _ _ (ex_intro _ thread (conj _ (conj _ (conj Context (conj Reg (conj Sent _)))))))).
  - reflexivity.
  - reflexivity.
  - intros r o m Safe Paid Receipt.
    pose proof (RootDelivery.delivered (result:=result) (OutsideStep:=E) w md os a ge c root l site b xs o m v s u pl rc ls K ro arr k pc r channel
      Program Setup Links Reach Replay Control Empty Site Args Safe Plan Ctx Framed Home Res Ret Amount State Back
      Saved ltac:(rewrite Amount in Pos;exact Pos) Room Child Frames Bank New (linked_origins _ _ Honest) Away Context Receipt) as BackAt.
    destruct (RootDelivery.resume Local w md os a ge c root mode s rc pop pc l site r start u m child channel
      Adapter Inv Paid Sent Straight Cut Next BackAt) as (next & Path & Run).
    exists next. split; [exact Path|now apply RootDelivery.adapter].
Qed.
