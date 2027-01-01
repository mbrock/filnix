(** A store may allocate a shadow array or mark the object it names.
    Both helpers use the physical stack loan while the public caller
    retains the destination as a [[root]]. *)
From Backend Require BufferedAccess BufferedBase BufferedFramed BufferedHeld FixedSender.
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Barrier Amd64Ensure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper.
From Backend Require SelectPollFrame SelectTrace SelectSuspended.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectStoreHelper.
From Backend Require RootSaved RootKind PacketRoot PacketTransfer BufferEntry.
Lemma store_retained w md c l v t name K ro arrays arr rt :
  (name = ensure_helper \/ name = barrier_helper) \/ name = "filc_prepare_to_return_with_data" ->
  BufferedAccess.ready w md c -> honest w rt -> checked_input w name v -> call_helper rt name v = Some t -> helper_prefix c v ->
  retained_on w md c l v K ro arrays -> borrows w (PacketTransfer.physical c) name v -> borrowed_storage w (PacketTransfer.physical c) name v t ->
  represents_memory w t (lc_mem l) -> keeps_heap w K (loans w name v) v t (lc_mem l) ro arrays K (lc_mem l) ro arr ->
  retained_on w md c l t K ro arr /\ lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros Kind Ready H Valid Call Prefix [_ Lock Apart Private Data Meta Shadows Initial Held Hidden] Loan
    (_ & _ & Locks & Same & Saved & _ & _ & Caches) Hist (_ & _ & NewHandles & Rules & Protect & Space & Stable).
  destruct (Locks Lock Apart) as [Lock' Apart']. split.
  - constructor; try assumption.
    + now apply (Stable _ Loan).
    + apply (cache_unchanged _ _ _ _ v t Data). destruct Kind as [[->| ->]| ->]; exact Caches.
    + exact (Protect _ Loan Meta).
    + exact (Rules _ Loan Shadows).
    + eapply keep_metadata; eassumption.
    + eapply BufferedHeld.helper_access with (name:=name); [exact Ready|exact H|exact Valid|exact Loan|exact Call|exact Prefix|eassumption|exact Held|apply (Space _ Loan)|auto|].
      intros lw cap Meta' Lower. eapply home_change; [exact Lower|reflexivity|auto|auto|auto|exact Meta'].
  - apply Same. destruct Kind as [[->| ->]| ->]; intros [Bad|[Bad|[Bad|[]]]]; discriminate.
Qed.
Theorem store_call_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc name base obj :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> BufferedAccess.setup w md c inner -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s curr u -> FixedSender.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released -> tls u = tls s ->
  object_region base (m_regions m) = Some obj -> r_life obj = Live ->
  (forall (K' : tracked), demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] -> K' base) ->
  (name = ensure_helper /\ reg64_at u RSI + 16 = addr base \/ name = barrier_helper) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall t (K' : tracked) arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    reaches mode c (S pc) t -> borrowed_storage w (PacketTransfer.physical c) name u t -> (forall d, K' d -> K d) -> K' base ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) ->
    (name = ensure_helper -> arr base = reg64_at t RAX /\ arr base <> 0) ->
    (name = barrier_helper -> arr = arrays) -> FixedSender.backed c t -> active_frame w md os a inner s next t ->
    retained_on w md c l t K' ro arr -> demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K' ro -> mapped_slots w outer K' m t -> lock_state w (bytes t) (tls outer) = released ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l curr run Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned Free TLS Found Life Dest Args Reach Line Done.
  assert (Kind : name = ensure_helper \/ name = barrier_helper) by tauto.
  refine (BufferedFramed.framed_call_by_access a c inner ge mode rep pc u w md K ro arrays s f original st locals cs b ins j m fuel pl rc name
    Valid Plain Reads Built H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS _ _ Reach Line _).
  - unfold frame_helper. tauto.
  - intros why Stop. destruct Kind as [->| ->]; [change (why = Exhausted) in Stop; subst why; now left|contradiction].
  - intros t small next ValidCall Loan Call Storage Prefix At Subset Before Roots Now Trace Recover.
    assert (Member : small base) by exact (Dest _ Now).
    pose proof (history_at _ _ _ _ _ _ _ _ Before) as Hist. pose proof (retained_heap _ _ _ _ _ _ _ _ Before) as Objects.
    assert (Effect : exists arr, thread_call 0 None u t /\ represents_memory w t m /\
      keeps_heap w small (loans w name u) u t m ro arrays small m ro arr /\
      (name = ensure_helper -> arr base = reg64_at t RAX /\ arr base <> 0) /\ (name = barrier_helper -> arr = arrays)).
    { destruct Args as [[-> Arg]| ->].
      - destruct (ensure_ok _ _ H small u t ValidCall Call) as [Conv Reserve].
        specialize (Reserve m ro arrays obj). cbn zeta in Reserve. rewrite Arg in Reserve.
        destruct (Reserve base eq_refl Hist Roots Objects Member Found Life) as (Nonzero & New & Stable).
        eexists. split; [exact Conv|]. split; [exact New|]. split; [exact Stable|].
        split; [intro; now rewrite oid_eqb_refl|discriminate].
      - destruct (barrier_ok _ _ H u t ValidCall Call) as [Conv Preserve].
        destruct (Preserve small m ro arrays Hist Roots Objects) as [New Stable].
        exists arrays. split; [exact Conv|]. split; [exact New|]. split; [exact Stable|]. split; [discriminate|auto]. }
    destruct Effect as (arr & Conv & New & Stable & Result & Same).
    destruct (store_retained w md c l u t name small ro arrays arr rt (or_introl Kind) (BufferedAccess.public _ _ _ _ Ready) H
      ltac:(destruct Kind as [->| ->]; exact ValidCall) Call Prefix Before Loan Storage New Stable) as [Ret Lock].
    destruct (Recover Conv) as (Back & After & Suspended & Active & Slots).
    apply (Done t small arr); try assumption. exact (eq_trans Lock Free).
Qed.
