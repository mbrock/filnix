(** A converted pointer can come from an integer argument. We recover
    its address bound from the original packet before following the
    [[temporary]] through the private body. *)
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64AuditCompiler Amd64File
  Located LocatedAllocation LocatedLive LocatedNeed LocatedTyped LocatedBindings Gimso
  SelectTerms SelectDriver SelectRep SelectRetained SelectRuntime SelectInv SelectFragment
  SelectLiveness SelectGenericWords SelectImport OpenIR OpenLocated.
From Backend Require ConvertedCut RemoteReplay MissEntry BufferBody SelectGenericLocal SelectPacket
  PacketFacts PacketRun SelectTyped SelectBank SelectForwardKeep LocatedSharedCaps Ledger History.
Import ListNotations.

(** The buffer stores a double as a long word. The conversion reads the
    same bits in either case, including when the result is a pointer. *)
Lemma parameters w md c before flags site ys words rc :
  MissEntry.entry w md c before flags site ys words rc ->
  let ps := fn_params (call_function c) in Forall2 LocatedResult.form (map fst ps) (firstn (length ps) ys).
Proof.
  intros (_ & (_ & Len & Call & _ & Given & _) & _) ps.
  set (args := buffer_args (site_args site)) in *.
  destruct (PacketFacts.described _ _ _ _ _ _ Given) as [Bound Canon].
  assert (Forms : Forall2 LocatedResult.form (map SelectPacket.arg_class args) (call_arguments c)).
  { clear -Bound Canon. induction Canon; [constructor|]. inversion Bound; subst.
    constructor; [destruct H as [C _]; destruct x,y; first [exact C|assumption]|auto]. }
  assert (Conv : convert ps args (call_arguments c) = Some ys).
  { unfold args. rewrite SelectGenericLocal.saved_conversion. unfold indirect_call_conv in Call. cbv zeta in Call.
    rewrite length_map, (proj2 (Nat.ltb_ge _ _) Len) in Call.
    match type of Call with context [map2_option ?h ?a ?b] => change (map2_option h a b) with (convert ps (site_args site) (call_arguments c)) in Call end.
    destruct (convert ps (site_args site) (call_arguments c)) eqn:Eq; [|discriminate]. now injection Call as ->. }
  assert (All : Forall2 LocatedResult.form (map fst ps) ys).
  { eapply convert_words; [exact Forms|unfold args,buffer_args;rewrite !length_map;exact Len|].
    rewrite length_map,firstn_map. exact Conv. }
  pose proof (Forall2_length All) as Size. rewrite length_map in Size. now rewrite firstn_all2 by lia.
Qed.

(** Each import supplies a typed result at the boundary. The actual
    linked execution remains separate so that the caller can recover
    the report for its own call site. *)
Lemma typed_after w md ge c before flags site ys words rc start l :
  program_ok md ge -> MissEntry.entry w md c before flags site ys words rc ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys start -> lreachable ge (layout_of md) start l ->
  located_operands (layout_of md) l /\ exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l)).
Proof.
  intros (V & Plain & Reads & [G Env]) Entry Replay Steps.
  pose proof (parameters _ _ _ _ _ _ _ _ _ Entry) as Params.
  destruct Entry as ((M & _ & _ & Body & _) & _).
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (fuel & fr & st & Neg & Frame & Load & Prefix).
  pose proof (append_core _ _ _ _ _ Prefix Steps) as Path.
  destruct (PacketRun.packet_run _ _ V Plain Reads ge _ (ys,call_arguments c) _ _ _ _ G M Frame Load l Path)
    as (state & Run & Link & _).
  assert (Initial : state_form md (mkConfig fr [] (call_memory c) fuel)).
  { split; [exact I|exact (entry_form md _ (ys,call_arguments c) fr V M Params Frame)]. }
  assert (Bytes : LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory c) fuel)))
    by exact (BufferBody.memory_ok _ _ _ Body).
  assert (Valid : LocatedMemory.canonical_memory (c_mem state) /\ state_form md state).
  { clear -Run V G Env Initial Bytes. induction Run; [eapply SelectTyped.import_step; eassumption|auto|].
    destruct (IHRun1 Initial Bytes). now apply IHRun2. }
  split; [|inversion Link; subst; eexists; eassumption].
  destruct (state_operands _ _ V (proj2 Valid)) as [Member Bound]. subst md.
  destruct (observe _ _ _ _ _ (needed_layout _ V Plain Reads) V Link) as [(Same & _ & _ & _ & Equal) _].
  destruct Same as (Fn & _ & _ & At). rewrite Fn in Member,Bound. rewrite At in Bound.
  intros n k Use K. pose proof K as Class. unfold layout_of in Class. rewrite allocated_inventory in Class.
  destruct (Bound n k Use Class) as (x & Lookup & Form).
  specialize (Equal _ n (loses_same _ _) Use). rewrite Lookup in Equal.
  exists x. split; [exact Equal|]. split; [|now apply canonical_at_class].
  rewrite <- Equal. symmetry. apply view_read.
  - exact (in_map fst _ _ K).
  - intros j J. unfold layout_of in J. rewrite allocated_inventory in J.
    now rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) J Class).
Qed.

(** At a cut the packet already describes the instruction's operands. *)
Lemma typed w md ge c before flags site ys words rc l :
  program_ok md ge -> MissEntry.entry w md c before flags site ys words rc ->
  RemoteReplay.replay LinkedIR.E_boundary md ge c ys l ->
  located_operands (layout_of md) l /\ exists D, LocatedLive.ready (lf_fn (lc_frame l)) D (lf_at (lc_frame l)).
Proof.
  intros P Entry Replay. exact (typed_after _ _ _ _ _ _ _ _ _ _ _ _ P Entry Replay (rt_refl _ _ _)).
Qed.

(** A location marker defines no names. A [[lower]] needed by the
    return instruction was therefore live before every such marker. *)
Lemma erased md f b xs j D : Validate.valid md = Some true -> In (IFunc f) md ->
  LocatedLive.ready f D (Exec b xs j) -> Fuse.prepared_insts xs = [] ->
  forall n, needed f (Exec b [] j) n -> needed f (Exec b xs j) n.
Proof.
  intros V M. revert D. induction xs as [|i xs IH]; intros D Ready Empty n Need; [exact Need|].
  destruct i; try discriminate. eapply carry; [exact Ready|apply instr| |intros []].
  exact (IH _ (LocatedSharedCaps.route_ready _ _ _ _ _ _ V M Ready (instr _ _ _ _ _)) Empty n Need).
Qed.

From Backend Require Import Amd64Word Amd64StaticUsesLines SelectMapFlow SelectStack SelectFlow SelectWindows.
From Backend Require ProviderRoot RootRecovery SelectLocalHomes SelectAuxPrivate RootDemand.
Local Open Scope Z_scope.

(** The packet binds converted parameters and saves the original
    words for later reads. The allocator needs only the history of
    writes to the resulting frame, regardless of the calling convention. *)
Lemma local_demands E w md ge c ys s l u next v K ro results :
  let lo := layout_of md in
  program_ok md ge -> In (IFunc (call_function c)) md -> RemoteReplay.replay E md ge c ys l ->
  local_path ge lo results l next -> slot_flow lo s l u (lf_store (lc_frame next)) v results ->
  SelectRep.active md s l u -> SelectRep.active md s next v -> metadata_kept w u v -> lc_mem next = lc_mem l ->
  body_demands w md l u K ro -> body_demands w md next v K ro.
Proof.
  intros lo (V & Plain & Reads & Env) Member Replay.
  destruct (RemoteReplay.path _ _ _ _ _ _ Replay) as (fuel & fr & st & _ & Frame & Load & Path).
  destruct (PacketRun.packet_run _ _ V Plain Reads ge _ (ys,call_arguments c) _ _ _ _ (proj1 Env) Member Frame Load l Path)
    as (state & Run & Link & _).
  refine (RootDemand.local_demands_body w md ge s l u next v K ro results V Plain Reads Env _).
  exists state. split; [exact Link|].
  exact (PacketRun.packet_history _ _ _ _ (ys,call_arguments c) _ _ _ _ V Plain (proj1 Env) Member Frame Run).
Qed.

(** The adapter saves its registers above the private frame. The
    machine's slot writes preserve those bytes and the collector's map.
    Both replays follow the same instructions to the next cut. *)
Lemma during E w md os {rt} (a : addresses rt (output_lines os)) ge c ys l u next v inner results before flags call words ctx :
  program_ok md ge -> origin_links w rt -> MissEntry.entry w md c before flags call ys words ctx ->
  lc_callers l = [] -> lf_fn (lc_frame l) = call_function c ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> (forall b, lf_at (lc_frame next) <> Enter b None) ->
  RemoteReplay.replay E md ge c ys l -> resident w md c l u ->
  ConvertedCut.anchor w md os a c ys inner u -> active_frame w md os a inner (call_machine inner) l u ->
  SelectRep.active md (call_machine inner) next v -> private_effect (call_machine inner) l u next v ->
  local_path ge (layout_of md) results l next -> lf_locals (lc_frame next) = lf_locals (lc_frame l) ->
  untouched_words (lo_place (layout_of md) (lf_fn (lc_frame l))) (call_machine inner) u v ->
  slot_flow (layout_of md) (call_machine inner) l u (lf_store (lc_frame next)) v results ->
  resident w md c next v /\ active_frame w md os a inner (call_machine inner) next v /\ ConvertedCut.anchor w md os a c ys inner v.
Proof.
  intros Program Origins ((Member & _ & _ & _ & Preserve & _) & _ & _ & _ & _ & No & _ & _ & _ & _ & _ & (_ & Apart & _) & _)
    CS Fn Before Control Actual Old Anchor Frame After (Mem & Callers & _ & Map & Same & Bytes) Path Locals Words Slots.
  pose proof Anchor as (pl0 & base0 & resume0 & _ & _ & _ & _ & Return0 & _ & _ & Loan0 & _).
  assert (Root : ProviderRoot.root c inner) by exact (conj (proj1 Return0) (conj (proj1 (proj2 Return0)) Loan0)).
  pose proof (ProviderRoot.below _ _ Root) as Low.
  destruct Root as (_ & (_ & _ & _ & _ & TLS & Lim & _) & _).
  pose proof (outer_change c _ u v (conj (Z.lt_le_incl _ _ Low) Lim) Map Bytes) as Private.
  pose proof (private_metadata_by _ _ _ _ _ Preserve Private) as Metadata.
  assert (Active : active_frame w md os a inner (call_machine inner) next v).
  { change (tls (call_machine c) + 24 <= limit (call_machine c) - stack_slack \/ stack (call_machine c) + 8 <= tls (call_machine c)) in Apart.
    eapply keep_frame_metadata; [exact Metadata|lia|exact Frame|exact After|exact Callers|exact Map|exact Same|exact Bytes]. }
  assert (Roots : resident w md c next v).
  { eapply RootRecovery.change_roots; [exact Preserve|exact Old|exact Mem|exact Map|exact Private|exact Same|exact Locals| |].
    - intros. apply SelectLocalHomes.absent. now rewrite Same,Fn.
    - intros K ro _ [Demand Forward] _ Init Scan.
      apply (proj1 (in_body w md c l u K ro Before)) in Demand.
      destruct (in_body w md c next v K ro Control) as [Next Waiting].
      split.
      + destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & rc & Plan & Ctx & Body).
        pose proof (body_frame _ _ _ _ _ Body) as Prior.
        refine (local_map_by w md os a c inner _ next u v u pl rc K (Z.lt_le_incl _ _ Low) TLS
          (SelectInv.links _ _ _ _ _ _ _ _ Frame) Preserve Origins (proj1 Program) _ _ _ Active Prior eq_refl Bytes Map Init Metadata _ _ _).
        * now rewrite Same,Fn.
        * now rewrite Same.
        * now rewrite Same.
        * rewrite Same. eapply SelectAuxPrivate.private_arrays; [exact (proj1 Program)|now rewrite Fn|exact Plan|exact Ctx|exact Metadata|exact Map| |exact (area _ _ _ _ _ _ _ _ Frame _ _ Plan Ctx)|].
          -- intros _ x n H. now rewrite Fn,No in H.
          -- unfold layout_of in Words. cbn [allocated_layout lo_place] in Words. unfold function_placement in Words. rewrite Plan,Ctx in Words.
             intros d Good Free _. exact (Words _ (SelectMoves.slot_align _ _ _ _ Good) Free).
        * rewrite Mem. rewrite (proj1 Prior) in Demand. intros d _. exact (flow_row _ _ _ _ _ _ _ _ _ _ _ _ Plan Ctx Slots Metadata Demand d).
        * now rewrite Mem.
      + destruct (local_demands E w md ge c ys _ l u next v K ro results Program Member Actual Path Slots
          (here _ _ _ _ _ _ _ _ Frame) After Metadata Mem (conj Demand Forward)) as [Live More].
        split; [exact (conj (proj2 Next Live) More)|apply Waiting]. exists []. rewrite Callers,CS. now split. }
  split; [exact Roots|]. split; [exact Active|].
  destruct Anchor as (pl & base & resume & Plan & Empty & Fresh & Child & Return & Addr & Tail & Loan & B & Prior & Meta & Links & Keep).
  exists pl,base,resume. repeat first [assumption|split]. intros p Range. rewrite Bytes; [now apply Keep|right;left;lia].
Qed.

(** At the next cut both replays have crossed the same private instructions. *)
Lemma advance E w md os {rt} (a : addresses rt (output_lines os)) ge c ys l pc u next j v before flags call words ctx :
  program_ok md ge -> origin_links w rt -> MissEntry.entry w md c before flags call ys words ctx ->
  ConvertedCut.first E w md os a ge c ys c l pc u ->
  (exists x, SelectDriver.site os md x next j) -> item_start os md j -> frame_ready next ->
  (exists inner, ConvertedCut.anchor w md os a c ys inner u /\ active_frame w md os a inner (call_machine inner) l u /\
    SelectRep.active md (call_machine inner) next v /\ private_step ge (layout_of md) (call_machine inner) l u next v) ->
  ConvertedCut.first E w md os a ge c ys c next j v.
Proof.
  intros Program Origins Entry (_ & _ & _ & CS & Fn & Before & Actual & Types & Account & Bank & Back & Old & Alive & _)
    Site Begin Control (inner & Anchor & Frame & After & Effect & results & Path & Keep & Slots).
  pose proof Keep as (Locals & _ & Words).
  pose proof (proj1 (proj1 Entry)) as Member.
  destruct (during E w md os a ge c ys l u next v inner results _ _ _ _ _ Program Origins Entry CS Fn
    (fun b => proj2 (proj2 (proj2 Before)) b None) (fun b => proj2 (proj2 (proj2 Control)) b None)
    Actual Old Anchor Frame After Effect Path Locals Words Slots) as (Roots & Active & Saved).
  destruct Effect as (Mem & Callers & _ & Map & Same & Bytes).
  pose proof (SelectForwardKeep.regions _ _ _ _ _ Path) as Regions.
  split; [reflexivity|]. split; [exact Site|]. split; [exact Begin|]. split.
  - congruence.
  - split; [congruence|]. split; [exact Control|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Actual Path)|].
    split; [exact (RemoteReplay.local _ _ _ _ _ _ _ _ Program Member Types Path)|].
    split; [exact (Ledger.advance _ _ _ _ Account (History.same _ _ _ Regions))|].
    split; [rewrite Locals;exact (SelectBank.change _ _ _ _ _ Bank Regions)|].
    split; [intros p H;rewrite Map;now apply Back|]. split; [exact Roots|]. split; [|now exists inner].
    exact (SelectLocalKeep.private_live _ _ _ _ _ _ _ _ Alive (here _ _ _ _ _ _ _ _ Frame) After
      (area _ _ _ _ _ _ _ _ Frame) (fun b => proj2 (proj2 (proj2 Before)) b None)
      (fun b => proj2 (proj2 (proj2 Control)) b None) Mem Callers Same Keep).
Qed.
