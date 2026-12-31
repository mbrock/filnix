(** The private body returns into the fixed [[fast-generic-convention|adapter]].
    We execute the remaining instructions and deliver the updated packet to the public caller. *)
From Backend Require BufferEntry.
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome Amd64Procedure Amd64File
  Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated SelectRep SelectTerms SelectStack SelectHeap SelectFootprint
  SelectRuntime SelectRetained SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectAdapterExit SelectRelease SelectAdapterResume SelectRouting PacketBodyCut.
From Backend Require SelectInv SelectFileExit PacketRoot Ledger.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require BufferedPop BufferedFinish BufferedDelivery BufferedResult BufferedTail BufferedBase BufferedOrigin FixedSender.
From Nanofil Require Import Machine.
From Backend Require Import SelectReleaseLocals.
Theorem resume E w md {rt code} (a : addresses rt code) (mode : routing a) ge cut rep c l pc v inner o (K : tracked) ro arr :
  let s := call_machine c in let b := call_machine inner in let m := lc_mem l in let r := fn_ret (call_function c) in
  let drop := BufferedPop.drop c in
  BufferedBase.ready w md c -> BufferedOrigin.fixed_buffer c = true -> returns_outside a c -> SelectInv.program_ok md ge -> open_reached E md ge c l ->
  lc_callers l = [] -> (forall n b, In (n,Some b) (lf_locals (lc_frame l)) -> ~ K b) ->
  (forall u, represents_memory w u m -> exists post, invalidate_locals (lf_locals (lc_frame l)) m = Some post /\ represents_memory w u post /\ released_locals K m post) -> lfinal ge (layout_of md) l o ->
  same_exit (Returned (caller_pc s)) o -> objects_fit (m_regions m) -> SelectFileExit.packet r o ->
  BufferedPop.at_tail a cut c inner pc -> BufferedBase.root c inner -> SelectFramed.restored inner (address_of a pc) v ->
  (forall x, stack b + 8 <= x < stack s + 8 -> bytes v x = bytes b x) ->
  exit_registers K ro m (Returned (caller_pc b)) (staged r v) o ->
  (forall p, o = Ret (WPtr p) -> home_lower w K m ro v (get_reg S64 RCX v) (ptr_cap p)) ->
  retained_on w md c l v K ro arr -> SelectInv.callers_linked w s s v ->
  lock_state w (bytes v) (tls s) = SelectRuntime.released -> FixedSender.backed c v ->
  word_at v (tls s) = limit s -> mapped_slots w s K m v -> Ledger.account w (call_memory c) m ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge (layout_of md) cut rep c false l pc v.
Proof.
  intros s b m r drop Ready Fixed Out Prog Path Empty Excl Release Final Exit Fit Packet
    Return Root Restore Same Words Pin Heap Links Lock Back Limit Pages Account.
  destruct (BufferedPop.pop a cut c inner pc v Return Root Restore Same) as (Gap & BX & Saved & Top & Save & Ret).
  destruct Return as (Allowed & Amount & Spacing & _ & _ & _ & _ & _ & _ & res & Kind & Here & Open).
  fold drop in Amount,Gap,Spacing. fold s in Gap,BX,Top,Save,Ret.
  assert (Low : limit s - stack_slack <= stack v).
  { destruct Root as (Hi & Floor & _). destruct Restore as (_ & SP & _). fold s b in Floor,SP.
    pose proof (get_reg_range S64 RSP s) as H. fold (stack s) in H. fold b s in Hi,Spacing.
    pose proof (get_reg_range S64 RSP b) as L. fold (stack b) in L. rewrite wrap_small in SP by lia. lia. }
  assert (Clear : get_reg S64 RAX v = 0).
  { unfold staged in Words. destruct (double_result r); destruct o as [[| |]| | | | | | | |]; cbn in Words; intuition. }
  refine (BufferedFinish.finish w md a mode ge (layout_of md) cut rep c l pc v r res drop Ready Out Allowed Kind Back BX Clear Amount
    Low Gap I Save Ret Here Open _).
  intros g h. set (t := SelectAdapterExit.restored c r (released drop g v) s false h).
  assert (Map : mapped t = mapped v) by (unfold t,SelectAdapterExit.restored,staged; destruct (double_result r);
    change (mapped (released drop g v) = mapped v); now rewrite released_map).
  assert (Agree : forall x, ~ cc s x -> bytes t x = bytes v x).
  { intros x X. unfold t. rewrite restored_bytes by exact X. apply (f_equal (fun f => f x) (released_bytes _ _ _)). }
  assert (Private : private_change s v t) by (intros x X; split; [apply Agree;tauto|now rewrite Map]).
  pose proof (BufferedBase.preserve _ _ _ Ready) as P.
  pose proof (private_metadata_by _ _ _ _ _ P Private) as Meta.
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ P Heap Map Private) as Kept.
  pose proof (BufferedResult.registers c v drop g h (proj1 Amount) Gap Saved Top) as Done.
  destruct (BufferedTail.maps w md c l v K ro arr Ready Heap Pages Top t Map Agree Done Meta Kept Links) as [Held Slots].
  refine (BufferedDelivery.deliver E w md ge c l v drop o K ro arr g h Ready Fixed Allowed Prog Path Empty Excl Release Final Exit Fit Packet
    (proj1 Amount) Gap Saved Top _ _ Kept Held _ _ _ Slots Account).
  - destruct o as [[| |]| | | | | | | |]; exact Words.
  - intros p Eq. exact (home_change w K K m m ro ro v t _ _ (Pin p Eq) eq_refl (fun _ H => conj H eq_refl) (fun _ _ H => H) (fun _ _ _ _ => eq_refl) Meta).
  - exact (eq_trans (proj2 (entry_stable _ _ _ P v t m (history_at _ _ _ _ _ _ _ _ Heap) Private)) Lock).
  - intros x X. change (mapped t x = mapped s x). rewrite Map. now apply Back.
  - change (word_at t (tls s) = limit s). rewrite <- Limit. apply read_at_agree. intros i I. cbn in I. apply Agree. unfold cc,cc_at. lia.
Qed.
