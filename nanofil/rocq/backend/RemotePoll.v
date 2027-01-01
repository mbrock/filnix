(** A converted caller can take a [[poll]] after assigning the next
    block's inputs. The collector must follow those new homes while
    the adapter keeps the saved arguments above the private frame. *)
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Flow Amd64ProcedureLoop Amd64Labels Amd64AuditCompiler Amd64StaticUsesLines Amd64Compiled Amd64File
  Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile SelectLayout SelectEdges SelectFragment
  SelectCopy SelectMoves SelectJump SelectReturn SelectDriver SelectInv SelectWindows SelectFamilies SelectRouting
  SelectTerms SelectPhiBindings SelectLiveness Amd64Step Amd64Asm Amd64Procedure Amd64LoopGuard Amd64AuditDecode
  Amd64Survives SelectIdentity.
From Backend Require SelectLocalJump SelectLocalPrefix SelectRuntime SelectFused PacketTransfer RootRoutes
  SelectLetRoute Amd64EmitFusion BufferEntry ConvertedLive ConvertedCut ConvertedDelivery RemoteReplay MissEntry
  ProviderRoot SelectRun SelectPhi SelectGoto RootPhi SelectEdgeState SelectHomes LocatedBindings
  LocatedMemory LocatedNeed LocatedLive LocatedCuts PacketRun SelectTyped BufferBody LinkedIR
  BufferedOrigin BufferedBase BufferedAccess BufferedPollCompose BufferedPhiMoves FixedSender
  RootPollWindow SelectPollRun SelectForwardWindow SelectLocalState.
From Backend Require Import SelectRetained SelectRuntimePoll SelectPollStep SelectPollDemand SelectStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Branch.
Context (E : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (mode : routing a) (ge : genv)
  (c : function_call) (ys : list Values.word) (call : call_site) (K : SelectFootprint.tracked).
Let lo := layout_of md.
Let initial := ConvertedCut.initial E w md os a mode ge c ys call.
Let result := ConvertedDelivery.returned E w ge call.
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Unique : unique_labels (output_lines os) = true.
Hypothesis Honest : SelectRuntime.honest w rt.
Hypothesis Program : program_ok md ge.

(** At block entry, the next instruction does not name the inputs of
    a phi. The allocator's live set still includes each input selected
    by this predecessor, so we can recover it from the packet replay. *)
Lemma incoming ro words rc f st locals cs dst p m fuel b d k pairs n :
  MissEntry.entry w md c K ro call ys words rc ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys (enter_at f st locals cs p (To dst) m fuel) ->
  find_block dst (fn_blocks f) = Some b -> In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
  exists x, lookup n (view (lo_place lo f) st) = Some x /\
    forall j, In (n,j) (function_temps f) -> word_at_class j x = Some x.
Proof.
  intros Entry Replay B Phi Src. pose proof Program as (V & Plain & Reads & [G Env]).
  pose proof (ConvertedLive.parameters _ _ _ _ _ _ _ _ _ Entry) as Params.
  destruct Entry as ((M & _ & _ & Body & _) & _).
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (z & fr & init & _ & Frame & Load & Path).
  destruct (PacketRun.packet_run _ _ V Plain Reads ge _ (ys,call_arguments c) _ _ _ _ G M Frame Load _ Path)
    as (state & Run & Link & _).
  assert (Initial : LocatedBindings.state_form md (mkConfig fr [] (call_memory c) z)).
  { split; [exact I|exact (LocatedBindings.entry_form md _ (ys,call_arguments c) fr V M Params Frame)]. }
  assert (Bytes : LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) z)))
    by exact (BufferBody.memory_ok _ _ _ Body).
  assert (Valid : LocatedMemory.canonical_memory (c_mem state) /\ LocatedBindings.state_form md state).
  { clear -Run V G Env Initial Bytes. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
    destruct (IHRun1 Initial Bytes). now apply IHRun2. }
  destruct Valid as [_ (_ & _ & Bound & D & R & Present)].
  change (LocatedLive.invariant LocatedNeed.needed lo md state (enter_at f st locals cs p (To dst) m fuel)) in Link.
  inversion Link; subst. cbn [fr_fn fr_at fr_env c_frame edge_label] in Bound,R,Present.
  match goal with A : LocatedLive.agree _ _ _ |- _ => rewrite <- (A n) end.
  - specialize (Present n (SelectPhi.incoming_name _ _ _ _ _ _ _ _ _ R B Phi Src)).
    destruct (lookup n _) as [x|] eqn:Read; [|contradiction]. exists x. split; [reflexivity|].
    intros j Member. specialize (Bound n j x Member Read). apply canonical_at_class.
    destruct j,x; first [exact Bound|exact I].
  - split; [eapply SelectPhi.incoming_name; eassumption|eapply LocatedNeed.source; eassumption].
Qed.

(** A coalesced assignment changes the live name without moving the
    payload or its lower word. *)
Lemma silent pm st p b :
  NoDup (map fst (pm_temps pm)) ->
  (forall d k pairs n, In (Phi d k pairs) (b_phis b) -> lookup p pairs = Some (Tmp n) ->
    exists x, lookup n (view pm st) = Some x /\ forall j, In (n,j) (pm_temps pm) -> word_at_class j x = Some x) ->
  forallb (SelectPhi.coalesced pm p) (b_phis b) = true ->
  exists e, phis_env ge (b_phis b) (Some p) (view pm st) = Some e /\
    Located.writes pm (map Single.phi_name (b_phis b)) (view pm st) e st st.
Proof.
  intros UniqueNames Read Silent. destruct (SelectPhi.bind_all ge pm st st p (b_phis b)) as (e & End & Bound).
  - intros d k pairs Member. apply forallb_forall with (x:=Phi d k pairs) in Silent; [|exact Member].
    unfold SelectPhi.coalesced in Silent. destruct (lookup _ pairs) as [[n| |]|] eqn:Pair; try discriminate.
    rewrite !andb_true_iff in Silent. destruct Silent as [[[Src Dst] SameHome] Lower].
    apply SelectPhi.member_class in Src,Dst. apply SelectHomes.same_home_eq in SameHome.
    destruct (Read d k pairs n Member Pair) as (val & Get & Class). exists (Tmp n),val. split; [reflexivity|]. split.
    + cbn [value_x]. rewrite Get. exact (Class k Src).
    + intros kind T. rewrite (LocatedCuts.unique_class _ d kind k UniqueNames T Dst), <- Get.
       rewrite (LocatedLive.view_read pm st n (read_temp pm st n k) (in_map fst _ _ Src)
         ltac:(intros q Q; now rewrite (LocatedCuts.unique_class _ n q k UniqueNames Q Src))).
       unfold read_temp. rewrite SameHome. destruct k; try reflexivity. apply SelectHomes.same_home_eq in Lower. now rewrite Lower.
  - exists e. split; [exact End|]. split; [|reflexivity].
    intros n k T Write. destruct (Bound n k T) as [R|[Miss SameCell]]; tauto.
Qed.

(** The branch has already selected its successor. We replay the
    assignments before scanning the stack, but choose which registers
    the IR loses only after the flag test and the possible call. *)
Theorem run ro words ctx x inner curr pc u p tag dst st locals cs m fuel v start source :
  let f := fn x in let rc := context x in let s := call_machine inner in
  let entry := enter_at f st locals cs p (Poll dst) m fuel in
  MissEntry.entry w md c K ro call ys words ctx -> returns_outside a c /\ BufferedBase.support w md os a mode c ->
  In x (items md) -> listing os (index x) f (lowered x) rc -> accepts_edge x p dst tag = true ->
  ConvertedCut.first E w md os a ge c ys c curr pc u -> ConvertedCut.anchor w md os a c ys inner u ->
  active_frame w md os a inner s curr u -> fuel < 0 -> (local_objects f = [] -> locals = []) ->
  local_path ge lo [] curr entry -> bytes v = bytes u -> locals = lf_locals (lc_frame curr) ->
  active md s entry v -> private_effect s curr u entry v -> reaches mode c start v ->
  lc_mem source = m -> lreachable ge lo source entry ->
  (forall j d, slot (rc_cx rc) KThread = Some d -> label_pc (output_lines os) (block_label (rc_cx rc) dst) = Some j ->
    RootPollWindow.interval_by (OutsideStep:=E) (result:=result) os md a ge mode rc p tag dst j c initial start) ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false source start v.
Proof.
  intros f rc s entry Entry Outside X Listed Check First Original Frame Neg Objects Jump Bytes Same Mid Effect Machine Equal BeforePoll Window.
  pose proof Program as (Valid & Plain & Reads & Env).
  pose proof First as (_ & _ & _ & Empty & Name & (_ & _ & _ & Before) & Actual & Types & Account & Bank & Back & Old & _).
  pose proof Effect as (Mem & Callers & _ & Map0 & Fn & _).
  destruct (ConvertedLive.during E w md os a ge c ys curr u entry v inner [] _ _ _ _ _ Program
    (SelectRuntime.linked_origins _ _ Honest) Entry Empty Name (fun b => Before b None) ltac:(discriminate)
    Actual Old Original Frame Mid Effect Jump Same (unchanged_words _ _ _ _ Bytes) (fixed_slots _ _ _ _ _ _ Bytes))
    as (Roots & State & Anchor).
  change (f = lf_fn (lc_frame curr)) in Fn. rewrite Name in Fn.
  change (cs = lc_callers curr) in Callers. rewrite Empty in Callers. change (m = lc_mem curr) in Mem.
  pose proof Entry as ((Parent & Label & _ & Public & Preserve & _) & _ & _ & _ & _ & No & _ & _ & Upper & _ & _ &
    (Low & Apart & Pages) & _ & Parents & _).
  pose proof Anchor as (pl & addr & resume & _ & _ & _ & _ & Return & _ & _ & Loan & Saved & _).
  pose proof Return as (Adapter & (Pop & _ & SP & Floor & Thread & Lim & Head & _) & _).
  assert (Below : stack s < stack (call_machine c)) by (unfold s; lia).
  assert (Buffered : BufferedOrigin.buffered c = true) by (unfold BufferedOrigin.buffered; now rewrite Adapter).
  assert (Setup : BufferedAccess.setup w md c inner).
  { constructor.
    - exact (conj Buffered (conj Preserve (conj (conj Low (conj Apart (conj Pages
        (conj (BufferBody.arrays_at_entry _ _ _ Public) Upper)))) (conj (ex_intro _ K Parents) (or_intror (conj Label Public)))))).
    - exact (conj Below (conj Floor (conj Thread (conj Lim (conj Head Loan))))).
    - intros q H. apply Saved. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Adapter) H). }
  assert (Map : FixedSender.backed c v).
  { intros q H. rewrite Map0. apply Back. unfold BufferedOrigin.lent in H. rewrite Buffered in H. exact (proj2 (PacketTransfer.physical_loan _ _ Adapter) H). }
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Actual Jump) as Run.
  pose proof (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Types Jump) as Replay.
  destruct (proj2 (ConvertedLive.typed _ _ _ _ _ _ _ _ _ _ _ Program Entry Replay)) as [D R].
  assert (History : body_history md entry).
  { destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (z & fr & init & _ & Start & Load & Path).
    destruct (PacketRun.packet_run _ _ Valid Plain Reads ge _ (ys,call_arguments c) _ _ _ _ (proj1 Env) Parent Start Load entry Path)
      as (state & Steps & Link & _). exists state. split; [exact Link|].
    exact (PacketRun.packet_history _ _ _ _ (ys,call_arguments c) _ _ _ _ Valid Plain (proj1 Env) Parent Start Steps). }
  unfold accepts_edge in Check. fold f rc in Check.
  destruct (find_block dst (fn_blocks f)) as [b|] eqn:Found; [|discriminate].
  rewrite !andb_true_iff in Check. destruct Check as [[Polls Test] Prefix].
  destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. fold f rc in At,Plan,Ctx.
  set (pm := allocated_placement f (lowered x) rc).
  assert (Place : lo_place lo f = pm) by (unfold lo,layout_of; cbn [allocated_layout lo_place]; unfold function_placement; now rewrite Plan,Ctx).
  pose proof (fun d k pairs n => incoming _ _ _ _ _ _ _ _ _ _ _ _ d k pairs n Entry Replay Found) as Read.
  set (exec := fun t => at_inst f t locals cs dst (b_insts b) (b_jump b) m (fuel-1)).
  set (test := (start + List.length (redge_moves rc p (To dst) tag))%nat).
  enough (Suffix : forall t y, reaches mode c test y -> FixedSender.backed c y -> ConvertedCut.anchor w md os a c ys inner y ->
    active_frame w md os a inner s (exec t) y -> resident w md c (exec t) y ->
    (forall z, loses (lo_poll lo f) t z -> lstep ge lo entry (exec z)) ->
    run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo (cuts os md) initial c false source test y).
  { destruct (redge_moves rc p (To dst) tag) eqn:Moves in Prefix.
    - unfold test in Suffix. rewrite Moves,Nat.add_0_r in Suffix.
      refine (Suffix st v Machine Map Anchor _ _ _).
      + destruct State. now constructor.
      + destruct Roots as (T & flags & arrays & Kept & Exclude & [Active _] & Older & Free).
        exists T,flags,arrays. split; [destruct Kept; now constructor|]. split; [exact Exclude|]. split; [|now split].
        apply at_cut.
        { intros pm' i j Win. pose proof (SelectForwardWindow.block_start _ _ _ [] _ Found eq_refl eq_refl _ _ _ Win) as FirstBlock.
          rewrite (SelectForwardWindow.no_poll _ _ _ _ _ p FirstBlock) in Polls. discriminate. }
        fold pm in Prefix. rewrite <- Place in Prefix. exact (phi_demands w md T m flags v f st locals dst p b D Valid At R Found Prefix Active).
      + rewrite Place in Read. destruct (silent pm st p b (valid_function_temps _ _ Valid At) Read Prefix) as (e & Phis & Writes).
        rewrite <- Place in Phis,Writes. intros z Lost. eapply SelectEdgeState.enter_written; try eassumption. now rewrite Polls.
    - rewrite <- Moves in Prefix.
      destruct (BufferedPhiMoves.edge_moves_by w md os rt a ge c inner s x st locals cs p dst m fuel b v (Enter dst (Some p)) _ source
        Program X Found Read History (rt_refl _ _ _) State (conj (Z.lt_le_incl _ _ Below) Lim) Prefix) as (done & Trace & End).
      destruct (SelectPhi.target_site os md Unique x dst b X Listed Found) as (j & _ & _ & Target & _).
      destruct (slot (rc_cx rc) KThread) as [d|] eqn:Slot.
      2: { unfold SelectPollFrame.check in Test. rewrite Slot in Test. rewrite !andb_true_iff in Test. intuition discriminate. }
      destruct (Window j d eq_refl Target) as (Here & _ & Inside & _).
      eapply RootRoutes.run_trace_from_by; [apply SelectPollRun.edge_stays|exact Trace|exact Here| |].
      + intros k Range. apply Inside. unfold rpollcheck. rewrite !length_app. cbn [List.length app]. lia.
      + intros y Done Reach. destruct (End y Done) as (last & e & Body & Mapped & Private & Keep & Flow & Phis & Writes & Words).
        fold f rc pm in Body,Phis,Writes,Words. rewrite <- Place in Body,Phis,Writes,Words.
        assert (Step : forall z, loses (lo_poll lo f) last z -> lstep ge lo entry (exec z)).
        { intros z Lost. eapply SelectEdgeState.enter_written; try eassumption. now rewrite Polls. }
        pose proof (RootPhi.written _ _ _ _ _ _ _ _ _ _ _ _ Valid At Found (Step last (loses_same _ _))) as Path.
        destruct (ConvertedLive.during E w md os a ge c ys entry v (exec last) y inner _ _ _ _ _ _ Program
          (SelectRuntime.linked_origins _ _ Honest) Entry Callers Fn ltac:(discriminate) ltac:(discriminate) Run Roots Anchor State
          (ex_intro _ (lowered x) (ex_intro _ rc (conj Plan (conj Ctx Body))))
          (conj eq_refl (conj eq_refl (conj Keep (conj Mapped (conj eq_refl Private))))) Path eq_refl Words Flow)
          as (Live & After & Saved').
        refine (Suffix last y (Reach Machine) _ Saved' After Live Step). unfold FixedSender.backed. now rewrite Mapped. }
  intros t y Reach Backed Held Active Live Step.
  refine (BufferedPollCompose.collect E w md os a ge mode result x c inner s start p tag dst st locals cs m fuel b D source initial t y
    Program Honest Built Unique X Listed Found Polls Test Window Setup Outside R History Equal BeforePoll Reach Backed Active
    ltac:(intro Ne; elim Ne; change (local_objects f = []); now rewrite Fn) Live _ _).
  - intros z last [->| ->]; apply Step; [apply loses_same|apply poll_loses].
  - intros j z last rest out Site Begin Written Strip Mapped Keep Resume Resident _.
    left. split; [reflexivity|]. split; [exact Site|]. split; [exact Begin|]. split; [exact Callers|]. split; [exact Fn|].
    split; [split; [reflexivity|split; [exact Objects|split; [change (fuel-1 < 0); lia|discriminate]]]|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Run Written) Strip)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent (RemoteReplay.local _ _ _ _ _ _ _ _ Program Parent Replay Written) Strip)|].
    cbn [out at_inst lc_mem lc_frame lf_locals]. split; [now rewrite Mem|]. split; [now rewrite Same,Mem|]. split.
    + intros q H. apply Mapped. unfold BufferedOrigin.lent. rewrite Buffered. exact (proj1 (PacketTransfer.physical_loan _ _ Adapter) H).
    + split; [exact Resident|]. exists inner. split; [|exact Resume].
      destruct Held as (pl' & base & r & A & B & C & D0 & F & G & I & J & L & N & O & P0 & Intact).
      exists pl',base,r. do 12 (split; [assumption|]). intros q Q. rewrite Keep by exact Q. now apply Intact.
Qed.
End Branch.
