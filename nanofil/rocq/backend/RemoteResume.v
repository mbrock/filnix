(** The private body returns to the variadic adapter with the outcome
    of the converted execution. The adapter restores its saved words
    and reports that outcome at the caller's result width. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease SelectAdapterResume SelectRouting PacketBodyCut.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderReturn SelectSnapshotLines BufferEntry BufferBody
  MissEntry ConvertedPath ConvertedDelivery PacketTransfer.
Import ListNotations.
Local Open Scope Z_scope.

(** The saved history starts with the converted prefix and the entire
    original [[snapshot]]. The two lists need not even have the same length. *)
Theorem resume E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c l pc v inner o K ro arr before flags site ys conv rc :
  let s := call_machine c in let b := call_machine inner in let m := lc_mem l in let r := fn_ret (call_function c) in
  let drop := PacketRoot.drop (call_function c) in
  MissEntry.entry w md c before flags site ys conv rc -> returns_outside a c -> SelectInv.program_ok md ge ->
  ConvertedPath.path E md ge c ys (call_arguments c) l ->
  lc_callers l = [] -> lf_locals (lc_frame l) = [] -> lfinal ge (layout_of md) l o ->
  same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) -> SelectFileExit.packet r o ->
  resume_at a c b pc -> borrowed c inner -> SelectFramed.restored inner (address_of a pc) v ->
  (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) ->
  exit_registers K ro m (Returned (caller_pc b)) v o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l v K ro arr -> SelectInv.callers_linked w s s v ->
  lock_state w (bytes v) (tls s) = SelectRuntime.released -> PacketRoot.backed c v ->
  word_at v (tls s) = limit s -> mapped_slots w s K m v -> Ledger.account w (call_memory c) m ->
  (forall res, Abi.adapter_return r = Some res -> forall j,
    (pc <= j < pc + List.length (SelectSnapshotLines.finish (call_label c) res drop))%nat -> cut j = false) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ConvertedDelivery.returned E w ge site) ge (layout_of md) cut rep c false l pc v.
Proof.
  intros s b m r drop Ready Out Prog Path Empty Locals Final Exit Fit Packet Return Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Account Open.
  pose proof Ready as ((_ & _ & _ & Body & Preserve & _) & _ & _ & _ & Allowed & _).
  refine (ProviderReturn.resume_by E _ w md a mode ge cut rep c l pc v inner o K ro arr Preserve
    (BufferBody.arrays_at_entry _ _ _ Body) _ Allowed Out Return Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Open _).
  - intros p Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    rewrite Map by (apply SelectRetained.lent_stack; cbn [PacketTransfer.physical call_machine]; lia).
    apply (BufferBody.pages _ _ _ Body). lia.
  - intros g h t Low Gap Saved Top Regs Pointer Kept Held Release Map End Slots.
    exact (ConvertedDelivery.deliver E w md ge c l v drop o K ro arr g h before flags site ys conv rc
      Ready Prog Path Empty Locals Final Exit Fit Packet Low Gap Saved Top Regs Pointer Kept Held Release Map End Slots Account).
Qed.
