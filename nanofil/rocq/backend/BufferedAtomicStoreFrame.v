(** An atomic store can collect the heap before it updates a pointer.
    When the helper returns, its writes must spare the private [[frame]]
    and the public adapter’s saved words. *)
From Backend Require BufferedBase BufferedFramed FixedSender.
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Barrier Amd64Ensure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper.
From Backend Require SelectPollFrame SelectTrace SelectSuspended.
From Backend Require Import SelectRouting SelectStoreHelper.
From Backend Require RootSaved RootScan RootKind RootHelper PacketRoot PacketTransfer ProviderRoot ColdOrigin BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectAtomicUpdate SelectAtomicStoreFrame.
From Backend Require BufferedAtomicInvoke.
Theorem atomic_frame_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os}
    (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc :
  let name := update_name false in
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> BufferedBase.setup w md c inner -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s curr u -> FixedSender.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> tls u = tls s ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall (K' : tracked), checked_input w name u -> borrows w (PacketTransfer.physical c) name u -> helper_prefix c u ->
    (forall d, K' d -> K d) -> retained_on w md c l u K' ro arrays -> rooted w K' u (word_at u (top u+8)) m ->
    demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) ->
    (forall t, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
      borrowed_storage w (PacketTransfer.physical c) name u t -> thread_call 0 None u t ->
      (forall y, stack u <= y < stack outer + 8 -> ~ (tls outer <= y < tls outer+24) -> bytes t y = bytes u y) ->
      FixedSender.backed c t /\ active_frame w md os a inner s next t /\
      suspended_demands w md c next t K' ro /\ demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] /\
      mapped_slots w outer K' m t) ->
    match call_helper rt name u with
    | None => helper_stop rt name u = Some Exhausted
    | Some t => borrowed_storage w (PacketTransfer.physical c) name u t -> reaches mode c (S pc) t ->
        exists next, lreachable ge (layout_of md) l next /\ run (cuts os md (S pc)) next (S pc) t
    end) -> run false l pc u.
Proof.
  intros name outer sy pm l curr run Valid Plain Reads Built H Setup Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS Reach Line Done.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  destruct (BufferedFramed.collect a c inner u w md K ro arrays s f original st locals cs b ins j m fuel pl rc
    Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS)
    as (Range & Align & Thread & Low & NZ & Prefix & small & Sub & Before & Roots & Now & Trace & Resume).
  fold outer in Range.
  eapply (BufferedAtomicInvoke.invoke_update_by w md a mode ge _ _ rep c l pc u false); [exact Ready|exact H|exact Built|exact Out|
    exact (history_at _ _ _ _ _ _ _ _ Heap)|exact (locks_at _ _ _ _ _ _ _ _ Heap)|change (limit outer - 0 <= stack u <= stack outer); lia|
    exact Align|exact Thread|exact Reach|exact Line|].
  intros ValidCall Loan. apply (Done small ValidCall Loan Prefix Sub Before Roots Now Trace).
  intros t next Storage Conv Bytes.
  destruct (atomic_intact _ (PacketTransfer.physical c) _ _ Bytes Thread Low NZ Storage Conv) as [Keep Origin].
  exact (Resume name t Storage Keep Origin).
Qed.
