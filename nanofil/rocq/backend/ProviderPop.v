(** The variadic body still owns its local objects when it reaches the
    return instruction. The adapter restores the public caller, who sees
    the same result after the body releases those objects. *)
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Procedure Amd64File Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated
  SelectRep SelectTerms SelectStack SelectHeap SelectFootprint SelectRuntime SelectRetained
  SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease SelectAdapterResume SelectRouting PacketBodyCut Amd64Step
  SelectCopy SelectLiveness SelectReleaseLocals.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderResult ProviderDelivery ProviderReturn
  PacketTransfer SelectSnapshotLines BufferEntry BTied BufferedDelivery RootEndLocals.
Import ListNotations.
Local Open Scope Z_scope.

(** The adapter takes its arguments from the thread buffer. Both descriptions
    of the caller's loan therefore end just above the return address. *)
Lemma loan c : PacketRoot.adapter c = true -> In (fn_ret (call_function c)) [RVoid;RClass W;RClass L;RClass P] ->
  BufferEntry.loan c = PacketRoot.lent c.
Proof.
  intros Test Kind. pose proof Test as Parts. unfold PacketRoot.adapter in Parts.
  apply Bool.andb_true_iff in Parts as [Var Label].
  assert (Buffer : BufferEntry.buffer c = true).
  { unfold BufferEntry.buffer,BufferEntry.label,Abi.public_object. rewrite Var.
    destruct Kind as [Eq|[Eq|[Eq|[Eq|[]]]]]; rewrite <- Eq; exact Label. }
  unfold BufferEntry.loan,BufferEntry.stack_words,PacketRoot.lent,PacketRoot.stack_end.
  now rewrite Test,Buffer.
Qed.

(** The exit contract receives the memory of the last IR instruction.
    The packet records both that memory and the result of cleanup. *)
Definition result E w ge c why v o pre := match why with
  | Returned k => BTied.returned E w ge c k v o pre
  | _ => ProviderDelivery.result E w ge c why v o pre
  end.

Lemma public E w ge c k v o pre : PacketRoot.adapter c = true ->
  In (fn_ret (call_function c)) [RVoid;RClass W;RClass L;RClass P] ->
  result E w ge c (Returned k) v o pre -> exists post, ProviderDelivery.result E w ge c (Returned k) v o post.
Proof.
  intros Test Kind (post & Packet & Account). exists post. split; [|intros;exact Account].
  unfold PacketRoot.result. rewrite Test. apply BTied.forget in Packet.
  rewrite (loan c Test Kind) in Packet. exact Packet.
Qed.

(** The private epilogue has already popped the machine frame. Its last
    live state supplies the local bindings that the IR must invalidate.
    The adapter only has to restore its own saved words. *)
Theorem resume E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c pc v inner o K ro arr
    st ls label j m fuel u pl rc xs :
  let s := call_machine c in let b := call_machine inner in let f := call_function c in let r := fn_ret f in
  let l := at_inst f st ls [] label [] j m fuel in let drop := PacketRoot.drop f in
  let first := at_inst f st ls [] label xs j m fuel in
  In (IFunc f) md -> local_requirements w md c -> SelectInv.program_ok md ge ->
  reached md ge c first -> open_reached E md ge c l ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  (local_objects f = [] -> ls = []) -> SelectLocalState.live w md c first u -> excludes_locals (lc_frame first) K ->
  lfinal ge (layout_of md) l o -> same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) ->
  SelectFileExit.packet r o -> Ledger.account w (call_memory c) m ->
  preservation w md c -> inline_space c ->
  (forall p, backed (PacketTransfer.physical c) v -> limit s - stack_slack <= p -> p <= stack s -> accessible S64 p v = true) ->
  In r [RVoid;RClass W;RClass L;RClass P] -> returns_outside a c ->
  resume_at a c b pc -> borrowed c inner -> SelectFramed.restored inner (address_of a pc) v ->
  (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) ->
  exit_registers K ro m (Returned (caller_pc b)) v o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l v K ro arr -> SelectInv.callers_linked w s s v ->
  lock_state w (bytes v) (tls s) = SelectRuntime.released -> PacketRoot.backed c v ->
  word_at v (tls s) = limit s -> mapped_slots w s K m v ->
  (forall res, Abi.adapter_return r = Some res -> forall j,
    (pc <= j < pc + List.length (SelectSnapshotLines.finish (call_label c) res drop))%nat -> cut j = false) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (result E w ge) ge (layout_of md) cut rep c false l pc v.
Proof.
  intros s b f r l drop first Member Laws Program Reach Path Plan Ctx Empty Live Excl Final Exit Fit Packet Account
    Preserve Space Access Kind Out Return Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Open.
  destruct (RootEndLocals.end_locals_by w md ge c f st ls [] label xs j m fuel u pl rc K
    Program Member Laws Reach Plan Ctx Empty Live Excl) as [[Away _] Release].
  refine (ProviderReturn.resume_by E _ w md a mode ge cut rep c l pc v inner o K ro arr Preserve Space Access
    Kind Out Return Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Open _).
  intros g h t Low Gap Saved Top Regs Pointer Kept Held Unlocked Map End Slots.
  exists l,o. split; [apply rt_refl|]. split; [exact Final|]. split; [exact Exit|].
  refine (BufferedDelivery.returned E w md ge c l t o K ro arr Member Program Path eq_refl Away Release
    Exit Fit Packet Final (ProviderResult.registers c v drop g h Low Gap Saved Top) _ Kept Held Unlocked _ End Slots Account).
  - intros post Gone. refine (ProviderResult.payload c v drop g h w K post ro o Kind Packet _
      (fun p Eq => SelectReleaseLocals.home Gone _ _ _ _ _ (Pointer p Eq))).
    destruct o as [[| |]| | | | | | | |]; try exact Regs.
    destruct Regs as [Flag [Data Lower]]. exact (conj Flag (conj Data (SelectReleaseLocals.lower Gone _ _ _ _ Lower))).
  - rewrite (loan c (proj1 Return) Kind). exact Map.
Qed.
