(** A fixed child returns to the private body of a variadic caller.
    The result moves restore the private frame. The caller still uses
    the public packet for both executions of the source program. *)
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
From Backend Require BufferedSplitReturn RemoteReplay RemoteSnapshot ConvertedCut MissEntry PacketRun PacketTransfer.

Lemma history w md ge c K ro call ys words ctx l :
  program_ok md ge -> MissEntry.entry w md c K ro call ys words ctx ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  BufferedHistory.history md ge l (RemoteReplay.replay LinkedIR.E_boundary md ge c ys) /\
  LocatedMemory.canonical_memory (lc_mem l).
Proof.
  intros Program Entry Replay. pose proof Program as (V & Plain & Reads & [G Env]).
  pose proof Entry as ((Member & _ & _ & Body & _) & _).
  split.
  - constructor.
    + exact (proj1 (RemoteSnapshot.pointers _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)).
    + exact (conj (proj1 Replay) (proj1 (proj2 Replay))).
    + intros next Step Keep [Fit Empty]. exact (RemoteReplay.advance _ _ _ _ _ _ _ Program Member Replay Step Keep Fit Empty).
  - destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (fuel & fr & st & _ & Frame & Load & Path).
    destruct (PacketRun.packet_run _ _ V Plain Reads ge _ (ys,call_arguments c) _ _ _ _ G Member Frame Load l Path)
      as (state & Steps & Link & _).
    assert (Same : lc_mem l = c_mem state) by (now destruct Link). rewrite Same.
    assert (Bytes : LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel)))
      by exact (BufferBody.memory_ok _ _ _ Body).
    clear -Steps Bytes Env. induction Steps; [|exact Bytes|auto]. destruct H.
    + eapply LocatedMemory.memory_step; eassumption.
    + exact (LinkedIR.bytes_ok _ _ _ _ H1).
Qed.

Theorem push {E : OpenIR.effect} {result : FileCall.exit_contract} (Local : local_exit result)
  w md os {rt} (a : addresses rt (output_lines os)) ge mode c root l site b pl rc u v pc xs zs dest K ro call ys words ctx :
  let s := call_machine root in let how := BufferedOrigin.packet ys (call_arguments c) in
  let inv := ConvertedCut.first E w md os a ge c ys in
  let f := lf_fn (lc_frame l) in let lo := layout_of md in let args := site_args site in
  let pop := import_pop args in let k := address_of a pc in
  let inner := SelectImport.invoke b xs (lc_mem l) v k in let child := call_machine inner in
  let lines := (release pop ++ rfast_result rc Registers (channels_of dest))%list in
  let last := (pc + length lines)%nat in
  program_ok md ge -> MissEntry.entry w md c K ro call ys words ctx -> BufferedRegister.bounded w c ->
  BufferedAccess.setup w md c root -> FixedSender.backed c u -> ConvertedCut.anchor w md os a c ys root u ->
  lc_callers l = [] -> f = call_function c -> RemoteReplay.replay E md ge c ys l ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l -> Ledger.account w (call_memory c) (lc_mem l) ->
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
  intros s how inv f lo args pop k inner child lines last Program Entry Bounded Setup Back Anchor CS Name Actual Replay Account
    Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth Home Res Site Args Ret Params Given Amount Room Even Prepared Bound Straight Cut Next.
  destruct (history _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay) as [History Canon].
  pose proof Anchor as (plan & addr & resume & Lower & Zero & Fresh & Child & Return & Lookup & NoCuts & Loan & Saved & Past & Meta & Links & Bytes).
  pose proof Return as (Test & _ & Address & _).
  refine (BufferedSplitReturn.push_by (result:=result) (how:=how) (E:=E) _ inv w md os a ge mode c root l site b pl rc s u v pc xs zs dest
    Program (proj1 Entry) Setup Past Bounded Back History Canon _ Residents Alive Range Honest State Control Member Suffix Plan Ctx Framed Depth
    Home Res Site Args Ret Params Given Amount Room Even Prepared Bound Straight Cut Next).
  intros r o m Safe Paid Sent Delivered.
  refine (BufferedSplitDelivery.resume_by Local w md os a ge c root mode s rc pop pc l site r u m child dest _ inv
    (BufferedAccess.private_root _ _ _ _ Setup) (ex_intro _ resume (eq_trans (f_equal (line_at a) Address) Lookup)) _ Sent Straight Cut Next Delivered).
  intros st z next Start Positioned Step After Ready Bank Map Current Roots Live Same.
  destruct (proj2 Safe (conj (proj1 Replay) (proj1 (proj2 Replay)))) as [_ _ [Fit Empty] Keep _].
  refine (conj eq_refl (conj Positioned (conj Start (conj CS (conj Name (conj Ready (conj
    (RemoteReplay.advance _ _ _ _ _ _ _ Program (proj1 (proj1 Entry)) Actual Step Keep Fit Empty)
    (conj After (conj (Ledger.advance _ _ _ _ Account Paid) (conj _ (conj _ (conj Roots (conj Live (ex_intro _ root (conj _ Current))))))))))))))).
  - unfold balance in Bank. rewrite CS in Bank. cbn [flat_map] in Bank. now rewrite app_nil_r in Bank.
  - intros x X. apply Map. unfold BufferedOrigin.lent,BufferedOrigin.buffered. rewrite Test. exact (proj1 (PacketTransfer.physical_loan _ _ Test) X).
  - exists plan,addr,resume. repeat first [assumption | split].
    intros p H. rewrite Same by exact H. now apply Bytes.
Qed.
