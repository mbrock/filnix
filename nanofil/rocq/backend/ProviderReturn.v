(** The private body returns to the [[fast-generic-convention|adapter]]. Its saved stack words
    and the caller's frame map suffice to finish the external return.
    Ordinary and converted calls use the same machine steps. Each
    supplies its own proof about the outcome in the return cell. *)
From Backend Require BufferEntry ProviderLoan PacketTransfer.
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease SelectAdapterResume SelectRouting PacketBodyCut Amd64Step.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger ProviderResult ProviderDelivery ProviderRoot ProviderFinish ColdOrigin SelectSnapshotLines ProviderTail.
Import ListNotations.
Local Open Scope Z_scope.

(** The adapter restores the stack and the collector's map before
    the caller interprets the return cell. *)
Theorem resume_by E result w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c l pc v inner o K ro arr :
  let s := call_machine c in let b := call_machine inner in let m := lc_mem l in let r := fn_ret (call_function c) in
  let drop := PacketRoot.drop (call_function c) in
  preservation w md c -> inline_space c ->
  (forall p, backed (PacketTransfer.physical c) v -> limit s - stack_slack <= p -> p <= stack s -> accessible S64 p v = true) ->
  In r [RVoid; RClass W; RClass L; RClass P] -> returns_outside a c ->
  resume_at a c b pc -> borrowed c inner -> SelectFramed.restored inner (address_of a pc) v ->
  (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) ->
  exit_registers K ro m (Returned (caller_pc b)) v o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l v K ro arr -> SelectInv.callers_linked w s s v ->
  lock_state w (bytes v) (tls s) = SelectRuntime.released -> PacketRoot.backed c v ->
  word_at v (tls s) = limit s -> mapped_slots w s K m v ->
  (forall res, Abi.adapter_return r = Some res -> forall j,
    (pc <= j < pc + List.length (SelectSnapshotLines.finish (call_label c) res drop))%nat -> cut j = false) ->
  (forall g h, let t := SelectAdapterExit.restored c r (released drop g v) s true h in
    0 <= drop -> stack v + drop = stack s - 24 ->
    (forall x, In x [RBP;R14;R15] -> get_reg S64 x v = get_reg S64 x s) -> top_link s v = top_link s s ->
    exit_registers K ro m (Returned (caller_pc s)) v o ->
    (forall p, o = Ret (WPtr p) -> home_lower w K m ro t (get_reg S64 RCX v) (ptr_cap p)) ->
    retained_on w md c l t K ro arr -> SelectInv.callers_linked w s s t ->
    lock_state w (bytes t) (tls s) = SelectRuntime.released -> PacketRoot.backed c t ->
    word_at t (tls s) = limit s -> context_slots w s K m t (stack t) ->
    finished result ge (layout_of md) c l (Procedure (Returned (caller_pc s))) t) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge (layout_of md) cut rep c false l pc v.
Proof.
  intros s b m r drop P Space Access Allowed Out
    (Adapter & Frame & Addr & Bound & res & Kind & Here) Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Open Deliver.
  destruct (ProviderRoot.pop c inner v _ (conj Adapter (conj Frame Loan)) Restore Same)
    as (Gap & BX & Saved & Top & Extra & Save & Ret). fold s drop in Gap,BX,Saved,Top,Extra,Save,Ret.
  destruct Frame as (Amount & _ & SP & Floor & _). fold drop s b in Amount,SP,Floor.
  assert (Low : limit s - stack_slack <= stack v) by lia.
  assert (Clear : get_reg S64 RAX v = 0) by (destruct o as [[| |]| | | | | | | |]; cbn in Words; intuition).
  refine (ProviderFinish.finish a mode ge (layout_of md) cut rep c l pc v r res drop Adapter Space Access Out Allowed Kind Back BX Clear Amount
    Low Gap Extra Save Ret Here (Open res Kind) _).
  intros g h. set (t := SelectAdapterExit.restored c r (released drop g v) s true h).
  assert (Map : mapped t = mapped v) by (unfold t,SelectAdapterExit.restored,staged; destruct (double_result r);
    change (mapped (released drop g v) = mapped v); now rewrite released_map).
  assert (Agree : forall x, ~ cc s x -> bytes t x = bytes v x).
  { intros x X. unfold t. rewrite restored_bytes by exact X. apply (f_equal (fun f => f x) (released_bytes _ _ _)). }
  assert (Private : private_change s v t) by (intros x X; split; [apply Agree;tauto|now rewrite Map]).
  pose proof (private_metadata_by _ _ _ _ _ P Private) as Meta.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ P Heap Map Private) as Kept.
  pose proof (ProviderResult.registers c v drop g h (proj1 Amount) Gap Saved Top) as Done.
  destruct (ProviderTail.maps w md c l v K ro arr P Heap Pages Top t Map Agree Done Meta Kept Links) as [Held Slots].
  refine (Deliver g h (proj1 Amount) Gap Saved Top _ _ Kept Held _ _ _ Slots).
  - destruct o as [[| |]| | | | | | | |]; exact Words.
  - intros p Eq. exact (home_change w K K m m ro ro v t _ _ (Pin p Eq) eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl) Meta).
  - exact (eq_trans (proj2 (entry_stable _ _ _ P v t m (history_at _ _ _ _ _ _ _ _ Heap) Private)) Lock).
  - intros x X. change (mapped t x = mapped s x). rewrite Map. now apply Back.
  - change (word_at t (tls s) = limit s). rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Agree. unfold cc,cc_at. lia.
Qed.

(** An ordinary entry uses the provider's declared parameter widths. *)
Theorem resume E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c l pc v inner o K ro arr :
  let s := call_machine c in let b := call_machine inner in let m := lc_mem l in let r := fn_ret (call_function c) in
  let drop := PacketRoot.drop (call_function c) in
  PacketRoot.Generic.ready w md c -> returns_outside a c -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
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
  run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderDelivery.result E w ge) ge (layout_of md) cut rep c false l pc v.
Proof.
  intros s b m r drop Ready Out Prog Path Empty Locals Final Exit Fit Packet Return Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Account Open.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as (_ & _ & _ & Allowed & _).
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry w md c) (or_intror Ready))) as P.
  refine (resume_by E _ w md a mode ge cut rep c l pc v inner o K ro arr P (PacketRoot.Generic.initial_cc _ _ _ Ready)
    (proj2 (ProviderLoan.physical _ _ _ Ready) v) Allowed Out Return Loan Restore Same Words Pin Heap Links Lock Back Limit Pages Open _).
  intros g h t Low Gap Saved Top Regs Pointer Kept Held Release Map End Slots.
  exact (ProviderDelivery.deliver E w md ge c l v drop o K ro arr g h Ready Prog Path Empty Locals Final Exit Fit Packet
    Low Gap Saved Top Regs Pointer Kept Held Release Map End Slots Account).
Qed.
Print Assumptions resume.
