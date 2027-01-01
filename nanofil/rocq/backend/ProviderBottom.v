(** The public variadic call and its private body share one IR frame.
    Its locals remain live while the body loads the result. The IR
    return and the public packet must agree on which objects it frees. *)
From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Procedure Amd64File Amd64StaticUsesLines Located LocatedAllocation Gimso OpenLocated
  SelectRep SelectTerms SelectStack SelectHeap SelectFootprint SelectRuntime SelectRetained
  SelectContext SelectMap SelectReturn SelectFramed SelectAdmission SelectDriver SelectFramedSafety
  SelectFile SelectRouting PacketBodyCut Amd64Step SelectCopy SelectLiveness SelectFragment SelectMoves
  Amd64Flow Amd64AuditCompiler Amd64Compiled SelectInv SelectWindows SelectTrack SelectLayout
  LocatedTyped LocatedBindings OpenIR SelectFamilies.
From Backend Require PacketRoot Ledger RootKind RootCut RootEntry RootEnd RootOuter RootLeave RootPosition
  PacketTransfer BufferEntry SelectTyped SelectSnapshotLines ProviderPop RootEndLocals.
Import ListNotations.
Local Open Scope Z_scope.

(** We use the facts about the public packet separately. The current
    entry check would otherwise force the list of locals to be empty. *)
Theorem bottom E w md os rt (a : addresses rt (output_lines os)) (mode : routing a) ge rep c inner x l pc u :
  let s := call_machine c in
  force_pieces (module_code_allocated md) = Some os -> site os md x l pc -> lc_callers l = [] ->
  fam_return x = true -> stays_on mode (emitted x) -> PacketRoot.adapter c = true ->
  In (fn_ret (call_function c)) [RVoid;RClass W;RClass L;RClass P] ->
  SelectTyped.inputs_ok md c -> local_requirements w md c -> preservation w md c -> inline_space c ->
  (tls s + 24 <= limit s - stack_slack \/ stack s + 8 <= tls s) ->
  (forall p, limit s - stack_slack <= p < stack s + 8 -> mapped s p = true) ->
  returns_outside a c -> program_ok md ge -> reached md ge c l -> objects_fit (m_regions (lc_mem l)) ->
  PacketRoot.backed c u -> RootKind.anchor w md os a c inner u -> frame_ready l ->
  RootCut.phase_at w md os a [] c inner l pc u -> resident w md c l u -> SelectLocalState.live w md c l u ->
  open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderPop.result E w ge) ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros s Pieces Site Bottom Ok Stay Test Allowed Inputs Laws Preserve Space Apart Pages Out Program Path Fit
    Back Anchor Control Phase Roots State PriorPath Account.
  destruct (RootOuter.position md os ge c x l pc Site Bottom Ok Path Control Allowed)
    as (X & Fn & -> & st & ls & b & xs & j & m & fuel & -> & Input & Code & Here & Prefix).
  set (first := at_inst (fn x) st ls [] b xs j m fuel) in *.
  set (last := at_inst (fn x) st ls [] b [] j m fuel) in *.
  destruct Phase as [[_ Phase]|[Suffix _]]; [|now elim (fresh_cut md os Pieces x X)].
  unfold RootKind.anchor in Anchor. rewrite Test in Anchor.
  destruct Anchor as (pl & base & resume & _ & _ & _ & _ & Return & Addr & Tail & Loan & _ & Prior & _ & _ & Keep).
  destruct Roots as (K & ro & arr & Heap & [Excl _] & [Demand _] & _ & Slots & Lock).
  pose proof (RootEnd.active_return_from w md os rt a inner _ u _ st ls b j m fuel xs (fresh_cut md os Pieces x X) Phase) as A.
  pose proof A as [_ _ _ _ _ _ _ _ Limit _].
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  pose proof Program as (V & Plain & Reads & Env).
  destruct (carry_path_member _ _ _ _ _ _ V Plain Reads Env (proj1 Inputs) Path Prefix) as (Last & _ & Live).
  assert (Typed : located_operands (layout_of md) last).
  { destruct Last as (n & init & entry & Neg & Start & Reach).
    refine (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Reads (proj1 Env) (proj1 Inputs) Start _ last Reach).
    intros state Run. apply state_operands; [exact V|].
    exact (SelectTyped.bindings_inputs md V ge c n init entry Env Inputs Start state Run). }
  pose proof (local_run _ _ _ _ _ Prefix) as Skip.
  pose proof (extend_run _ _ _ _ _ _ PriorPath (OpenLocated.lift_run _ _ _ _ _ Skip)) as Actual.
  pose proof (proj1 (proj2 Control)) as Empty.
  destruct (RootEndLocals.end_locals_by w md ge c (fn x) st ls [] b xs j m fuel u _ _ K
    Program (proj1 Inputs) Laws Path Plan Ctx Empty State Excl) as [_ Release].
  destruct (Release u (history_at _ _ _ _ _ _ _ _ Heap)) as (after & Pop & _).
  assert (LastHeap : retained_on w md c last u K ro arr) by (destruct Heap;constructor;assumption).
  unfold last in Actual,LastHeap. rewrite Fn in Actual,LastHeap.
  pose proof (fun p v o => RootEnd.leave_from E (ProviderPop.result E w ge) w md a mode ge (cuts os md) rep c inner p resume u
    (context x) st ls b j m fuel K ro arr v o first Preserve Apart Return Loan Addr Prior Keep LastHeap Lock Back Slots Limit) as Run.
  rewrite <- Fn in Run.
  assert (Uncut : cuts os md resume = false).
  { pose proof Return as (_ & _ & _ & _ & res & Kind & _). apply (Tail res Kind).
    unfold SelectSnapshotLines.finish. rewrite length_app. cbn [List.length]. lia. }
  destruct (RootLeave.uninterrupted md os x j Input Code) as [Clear Nonempty].
  refine (RootPosition.segment E md os a mode ge c _ rep (fun dst next v => dst = Some (Resume resume) /\ next = last /\
    run_by mode (OutsideStep:=E) BufferEntry.owned (ProviderPop.result E w ge) ge (layout_of md) (cuts os md) rep c false last resume v)
    _ _ first u Nonempty Here Stay (straight md os Pieces x _ X eq_refl Clear) _ _).
  2: { intros dst next v k (-> & -> & Finish) Target. change (k = resume) in Target. now rewrite Target,Uncut. }
  rewrite Code. refine (RootEntry.transport a c inner ge _ _ _ _ _ _ _ _
    (conj Test (conj (proj1 (proj2 Return)) Loan)) _ (fun _ _ _ H => H)).
  refine (RootEnd.loads_by w md os rt a ge c inner x st ls b j m fuel u xs K ro _ _ after Pop X Input Preserve Typed A _ _).
  - intros n ptr Class Need Free Read z0 Slot.
    exact (Demand n ptr Class (proj1 (Live n Need Class Free z0 Slot)) Free Read z0 Slot).
  - intros p v o F G H M B L S P W. refine (Run p v o F G H M B L S P W Skip _).
    intros z Final Exit Packet Rest Same Regs Pin Kept Links Free Mapped End Scan.
    unfold first,last in *. rewrite Fn in Path,Plan,Ctx,Empty,State,Excl,Final,Packet,Kept |- *.
    refine (ProviderPop.resume E w md a mode ge (cuts os md) rep c resume z inner o K ro arr st ls b j m fuel u _ _ xs
      (proj1 Inputs) Laws Program Path Actual Plan Ctx Empty State Excl Final Exit Fit Packet Account Preserve Space _
      Allowed Out Return Loan Rest Same Regs Pin Kept Links Free Mapped End Scan Tail).
    intros q Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
    rewrite Map by (apply SelectRetained.lent_stack; cbn [PacketTransfer.physical call_machine]; lia).
    apply Pages. unfold s. lia.
Qed.
