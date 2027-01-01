(** A helper can collect the heap while an adapter waits for its private
    body. We trace the private [[frame]] and its callers, then use the
    public stack loan to recover both the frame and the adapter. *)
From Backend Require BufferedHelper.
From Backend Require BufferedAccess BufferedBase FixedSender BufferedScan BufferedPins.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64Barrier Amd64Ensure Amd64File Amd64AuditCompiler Amd64StaticUsesLines
  Located LocatedAllocation Gimso SelectTerms SelectRep SelectStack SelectInv SelectDriver SelectReturn
  SelectRuntime SelectRetained SelectRuntimePoll SelectPoll SelectGetter SelectHelper SelectCold SelectCopy
  SelectGetterFrame SelectFile SelectCollect SelectMap SelectMapHelper.
From Backend Require SelectPollFrame SelectTrace SelectSuspended.
From Backend Require Import SelectRouting SelectStoreHelper.
From Backend Require RootSaved RootScan RootKind PacketRoot PacketTransfer ProviderRoot ColdOrigin BufferEntry.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** An atomic store and a barrier have different failure rules. Both
    helpers see the same live slots and must preserve the same return
    address. We can trace those slots before choosing either helper. *)
Lemma collect_access {rt os} (a : addresses rt (output_lines os)) c inner u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  validated md -> plain_module md -> no_dropped_reads md -> honest w rt -> BufferedAccess.setup w md c inner ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s curr u -> FixedSender.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> tls u = tls s ->
  limit outer <= stack u <= stack outer /\ stack u mod 16 = 0 /\ tls u = tls outer /\
  stack u <= top u /\ top u <> 0 /\ helper_prefix c u /\ exists (K' : tracked),
    (forall d, K' d -> K d) /\ retained_on w md c l u K' ro arrays /\ rooted w K' u (word_at u (top u+8)) m /\
    demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] /\
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) /\
    forall name t, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
      borrowed_storage w (PacketTransfer.physical c) name u t -> intact w (PacketTransfer.physical c) u t ->
      word_at t (top u+8) = word_at u (top u+8) ->
      FixedSender.backed c t /\ active_frame w md os a inner s next t /\
      suspended_demands w md c next t K' ro /\ demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] /\
      mapped_slots w outer K' m t.
Proof.
  intros outer sy pm l curr Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedAccess.preserve _ _ _ Ready) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Setup)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Setup) as (_ & _ & T & Lim & Top & _).
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Apart & _).
  fold outer in Below,T,Lim,Top,Apart.
  assert (Saved : top (call_machine inner) = top outer).
  { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
  assert (Private : suspended_demands w md inner l u K ro).
  { unfold suspended_demands in Wait |- *. cbv zeta in Wait |- *. unfold top_link in Top |- *. now rewrite T,Top. }
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
  pose proof (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ State) Parents Private) as All.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & Thread).
  destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & P & C & Body).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame_by outer pm rc s st u Apart
    (fun p => BufferedScan.stack_word_access _ _ _ outer p Ready ltac:(intros x X; reflexivity))
    Check Area Body ltac:(lia) ltac:(lia) ltac:(lia)
    (entry_aligned _ _ _ _ _ _ _ _ State) TLS) as (Range & Align & Protect & NZ & _ & _ & End & Sep & _).
  assert (Framed : rc_framed rc = true) by (unfold SelectPollFrame.check in Check; rewrite !andb_true_iff in Check; tauto).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  assert (Low : stack u <= top u).
  { rewrite (proj1 (previous _ _ _ Frame Framed TLS)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  destruct (current_origin _ _ _ _ _ _ _ _ State _ _ Plan Ctx Framed) as (which & Either & Symbol).
  rewrite <- (proj1 (previous _ _ _ Frame Framed TLS)) in Symbol.
  set (small := scanned w K u (word_at u (top u+8)) m).
  assert (Current : retained_on w md c curr u K ro arrays) by (destruct Heap; constructor; assumption).
  assert (Frozen : forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) outer (addr i)).
  { exact (BufferedPins.frozen_at_access _ _ _ Ready). }
  destruct (collect_frame_by w md rt c inner curr s u ls _ which pl rc K ro arrays original Valid Plain Reads Preserve H Frozen
    (BufferedScan.frozen_handles_access _ _ _ Ready)
    ltac:(intros p L U; apply (BufferedScan.stack_word_access _ _ _ u p Ready Map); fold outer; lia) T Saved Chain Parents
    ltac:(lia) TLS NZ Fn Plan Ctx Framed Body Either Symbol Current Live (proj2 (proj2 Scanned)) All) as (Kept & Roots & Now & Older).
  assert (Before : retained_on w md c l u small ro arrays) by (destruct Kept; constructor; assumption).
  assert (Prefix : helper_prefix c u).
  { pose proof (active_prefix inner _ _ _ _ _ _ Chain Frame Framed (eq_trans TLS Thread) ltac:(lia) NZ ltac:(lia)) as Pre.
    unfold helper_prefix in Pre |- *. cbv zeta in Pre |- *. fold outer.
    unfold top_link in Pre |- *. rewrite T,Saved in Pre. destruct Pre as (_ & Ne & Bound & Prefix).
    split; [lia|]. split; [exact Ne|]. split; [lia|exact Prefix]. }
  pose proof (SelectRuntime.linked_origins _ _ H) as Origins.
  pose proof (proj1 (BufferedScan.active_shape_access w md os rt a inner c s curr u K ro arrays Valid Setup Origins Map Fn State Current (proj1 Scanned))) as Shape.
  pose proof (collect_map_by w md os rt a c inner s curr u u K ro arrays pl rc which _ Valid Preserve Origins T Shape Fn Plan Ctx Framed State Current Scanned
    ltac:(fold outer; unfold top_link; rewrite <- T,<- Thread,<- TLS; reflexivity) eq_refl eq_refl Either Symbol) as [Small Trace].
  split; [lia|]. split; [exact Align|]. split; [congruence|]. split; [exact Low|]. split; [exact NZ|].
  split; [exact Prefix|]. exists small. split; [intros d P; exact (proj1 P)|].
  split; [exact Before|]. split; [exact Roots|]. split; [exact Now|]. split; [apply Trace; discriminate|].
  intros name t next Storage Keep Origin.
  assert (Loaned : forall x, lent inner x -> lent (PacketTransfer.physical c) x).
  { intros x X. pose proof (BufferedPins.subloan_access _ _ _ _ Setup x X) as L. unfold BufferedOrigin.lent in L. now rewrite (proj1 Ready) in L. }
  assert (Safe : intact w inner u t).
  { destruct Keep as [Regs Head Bound Links Maps Stack Meta Rows Arrays]. constructor; try assumption.
    - unfold top_link. rewrite T. exact Head.
    - rewrite T. exact Bound.
    - intros x X. now apply Maps,Loaned.
    - intros x [X Hi] Away. rewrite T in Away. apply Stack; [split; [now apply Loaned|change (x < stack outer+8); lia]|exact Away].
    - rewrite T. exact Arrays. }
  assert (Back : FixedSender.backed c t).
  { intros x X. pose proof X as L. unfold BufferedOrigin.lent in L. rewrite (proj1 Ready) in L. rewrite (proj1 Storage x L). exact (Map x X). }
  split; [exact Back|].
  refine (proj2 (returned_by w md os rt a inner c s f st locals cs b ins j m fuel u t pl rc ls small ro small ro original arrays Preserve Origins Fn T Saved (Z.lt_le_incl _ _ Below) Shape _ Kept Small State (BufferedPins.backing_access _ _ _ _ Setup _ Map) Chain Parents
    Plan Ctx Framed Body Protect NZ Low ltac:(lia) ltac:(lia) ltac:(lia) Safe (or_introl Origin)
    (proj1 (proj2 (proj2 (proj2 (proj2 Storage))))) ltac:(split; auto) Now Older)).
  apply (BufferedScan.stack_word_access _ _ _ t _ Ready Back); fold outer; unfold stack_slack; lia.
Qed.

Theorem framed_call_by_access {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc name :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f original locals cs b ins j m fuel in let curr := at_inst f st locals cs b ins j m fuel in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts os md) rep c in
  validated md -> plain_module md -> no_dropped_reads md -> compiles_to_amd64 md (output_lines os) ->
  honest w rt -> BufferedAccess.setup w md c inner -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  SelectPollFrame.check pm rc = true -> active_frame w md os a inner s curr u -> FixedSender.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> tls u = tls s -> frame_helper name ->
  (forall why, allowed_stop w name u why -> finished result ge (layout_of md) c l (RuntimeStop name why) u) ->
  reaches mode c pc u -> nth_error (output_lines os) pc = Some (ins0 "call" [plt name]) ->
  (forall t (K' : tracked), let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    valid_call w name u -> borrows w (PacketTransfer.physical c) name u -> call_helper rt name u = Some t ->
    borrowed_storage w (PacketTransfer.physical c) name u t -> helper_prefix c u -> reaches mode c (S pc) t ->
    (forall d, K' d -> K d) -> retained_on w md c l u K' ro arrays -> rooted w K' u (word_at u (top u+8)) m ->
    demands w md K' m ro u (lc_frame l) (get_reg S64 RBP u) [] ->
    (SelectLocalState.live w md c l u -> local_roots w md c l u K ro -> local_roots w md c l u K' ro) ->
    (thread_call 0 None u t -> FixedSender.backed c t /\ active_frame w md os a inner s next t /\
      suspended_demands w md c next t K' ro /\ demands w md K' m ro t (lc_frame l) (get_reg S64 RBP t) [] /\
      mapped_slots w outer K' m t) ->
    run (cuts os md (S pc)) l (S pc) t) -> run false l pc u.
Proof.
  intros outer sy pm l curr run Valid Plain Reads Built H Setup Out Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS Kind Stops Reach Line Done.
  pose proof (BufferedAccess.public _ _ _ _ Setup) as Ready.
  destruct (collect_access a c inner u w md K ro arrays s f original st locals cs b ins j m fuel pl rc
    Valid Plain Reads H Setup Fn Plan Ctx Check State Map Heap Live Wait Scanned TLS)
    as (Range & Align & Thread & Low & NZ & Prefix & small & Sub & Before & Roots & Now & Trace & Resume).
  fold outer in Range.
  eapply (BufferedHelper.line_access w md a mode ge _ _ rep c l pc u name); [exact Ready|exact H|exact Built|exact Out|exact Reach|exact Line| |destruct Kind as [->|[->|[->| ->]]]; discriminate| | |exact (history_at _ _ _ _ _ _ _ _ Heap)|exact (locks_at _ _ _ _ _ _ _ _ Heap)|destruct Kind as [->|[->|[->| ->]]]; intros Bad; discriminate| |].
  - destruct Kind as [->|[->|[->| ->]]]; reflexivity.
  - destruct Kind as [->|[->|[->| ->]]]; unfold reporter; simpl; intuition discriminate.
  - split; [destruct Kind as [->|[->|[->| ->]]]; change (limit outer <= stack u <= stack outer); lia|].
    split; [exact Align|]. split; [now left|]. right. right.
    destruct Kind as [->|[->|[->| ->]]]; unfold site_helpers; simpl; tauto.
  - exact Stops.
  - intros t ValidCall Loan Call Storage At.
    exists l. split; [apply rt_refl|]. apply (Done t small ValidCall Loan Call Storage Prefix At Sub Before Roots Now Trace). intro Conv.
    destruct (store_intact _ (PacketTransfer.physical c) _ _ _ (or_introl Kind) Thread Low NZ Storage Conv) as [Keep Origin].
    exact (Resume name t Storage Keep Origin).
Qed.

Definition collect {rt os} a c inner u w md K ro arrays s f original st locals cs b ins j m fuel pl rc V P R H S :=
  @collect_access rt os a c inner u w md K ro arrays s f original st locals cs b ins j m fuel pl rc V P R H
    (BufferedAccess.prepared _ _ _ _ S).
Definition framed_call_by {OutsideStep result rt os} a c inner ge mode rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc name V P R B H S :=
  @framed_call_by_access OutsideStep result rt os a c inner ge mode rep pc u
    w md K ro arrays s f original st locals cs b ins j m fuel pl rc name V P R B H (BufferedAccess.prepared _ _ _ _ S).
