(** The compiler clears the payload and shadow array before publishing
    the new local in the [[frame]]. The corresponding IR step consumes
    one reservation and leaves the rest for the following declarations. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import SelectFootprint SelectRouting SelectLetRoute Text Asm Plan Layout Emit Regs Fuse EmitInst Amd64Word Amd64Memory
  Amd64Machine Amd64Step Amd64AllocatedHome Amd64Procedure Amd64LoopGuard Amd64AuditCompiler
  Amd64File Amd64Compiled Amd64StaticUsesLines Amd64EmitListing Located LocatedAllocation Gimso
  SelectRep SelectFile SelectDriver SelectLayout SelectInv SelectCopy SelectFragment SelectSpill SelectWindows
  SelectLocalWindow SelectLocalPrefix SelectLocalInit SelectLocalState SelectLocalSpace SelectLocalGrant
  SelectLocalZero SelectLocalPublish SelectLocalPrivate SelectLocalRoots SelectLocalSource SelectLocalAdvance SelectAuxLayout SelectLocalFresh.
From Backend Require SelectRuntime SelectRetained SelectALU SelectLocalApart SelectMap SelectAuxCut SelectAuxPrivate.
From Backend Require SelectPointerDemand.
From Backend Require SelectLifetime SelectLocalRun RootReadWindow RootDeclarationGrant RootEndLocals RootLocalPrivate
  RootSegment RootKind RootSaved RootCarry PacketRoot AdapterExit AdapterCases RootCut Ledger ImageOrigin BufferEntry ProviderDelivery.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require BufferedEndLocals BufferedDeclarationGrant BufferedLocalPrivate BufferedReadWindow.
Theorem run {how : BufferedOrigin.binding} E w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  force_pieces (module_code_allocated md) = Some os -> SelectRuntime.origin_links w rt ->
  forall x c inner l pc u, BufferedOrigin.buffered c = true -> fam_local x = true -> site os md x l pc -> reaches route c pc u ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] c inner l pc u ->
  OpenLocated.open_reached E md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l pc u.
Proof.
  intros Built Origins x c inner l pc u Test Ok Site Machine Inv Actual Account. apply BufferedSegment.provider.
  destruct (SelectLocalRun.lines_local os md _ Ok) as (eb & k & idx & id & Act & Check & Empty & Nonempty & Lines).
  destruct (BufferedReadWindow.instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & _ & Neg & _) & State & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & [End Begin] & Next).
  change (fuel < 0) in Neg.
  destruct (local_source _ _ _ One Pick) as (n & lead & trail & Code & Lead & Trail).
  set (tail := trail ++ extra). assert (Skip : prepared_insts tail = []) by (unfold prepared_insts,tail in *; now rewrite flat_map_app,Trail,Extra).
  set (ins := lead ++ LocalAlloc id n :: tail ++ rest).
  assert (Source : source g ++ extra ++ rest = ins) by (unfold ins,tail; rewrite Code,<- !app_assoc; reflexivity).
  rewrite Source in State,Body,Inv,Actual,Account |- *.
  destruct (item_facts _ _ (proj1 Site)) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  destruct Inv as [Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.member _ _ _ Ready) as Parent.
  pose proof Program as (Valid & _). apply andb_true_iff in Check as [Once All].
  destruct (fn_blocks (fn x)) as [|first bs] eqn:Blocks; [discriminate|]. injection B as ->.
  pose proof (proj1 (entry_only _ _ _ Once Blocks)) as Decl.
  assert (Later : declarations ins = (id,n)::declarations rest).
  { unfold ins. rewrite (skip_declarations _ _ Lead). change ((id,n)::declarations (tail ++ rest) = (id,n)::declarations rest).
    now rewrite (skip_declarations _ _ Skip). }
  rewrite Body in Decl. unfold declarations in Decl. rewrite flat_map_app in Decl.
  fold (declarations (flat_map source pre)) (declarations ins) in Decl. rewrite Later in Decl.
  assert (Member : In (id,n) (local_objects (fn x))) by (rewrite Decl; apply in_or_app; right; now left).
  assert (Has : local_objects (fn x) <> []) by (intro Bad; now rewrite Bad in Member).
  pose proof (last_declaration _ _ _ _ _ _ Valid At Decl) as Last.
  destruct (Live Has) as (_ & Fn & _ & _ & Low & Span & _ & Reserve & Checks).
  pose proof (active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State)) as BP. rewrite BP in Checks.
  specialize (Checks _ _ Plan Ctx id n Member). cbn [at_inst lc_frame lc_mem lf_fn lf_at lf_locals remaining] in Checks,Reserve,Fn,Span,Low.
  rewrite Later in Checks,Reserve. cbn [existsb fst] in Checks. rewrite Walk.name_eqb_refl in Checks.
  destruct Checks as [Layout Pending]. pose proof (Reserve ltac:(discriminate)) as Room.
  set (base := used_to w (at_inst (fn x) st locals cs (b_label b) ins (b_jump b) m fuel)) in *.
  assert (Pos : 0 <= n).
  { unfold layout_ok in Layout. destruct (storage _ _) as [[o r]|]; [|discriminate].
    rewrite !andb_true_iff,Z.leb_le in Layout. tauto. }
  pose proof (stride_spec n) as Stride. pose proof (budget_nonnegative (declarations rest)) as Bound.
  pose proof (proj1 (proj2 (proj2 Room))) as Limit. cbn [budget] in Limit.
  set (space := SelectRuntime.local_space w) in *.
  assert (High : base+n <= snd space) by lia. assert (Strict : base < snd space) by lia.
  destruct (BufferedDeclarationGrant.grant w md ge c (fn x) st locals cs (b_label b) (b_jump b) lead tail rest m fuel u id n base
    Program Parent Path Replay Lead Skip (proj1 Pending) Pos Room) as (Fresh & Remaining & Run & Reached & Replayed & Transfer).
  set (curr := at_inst (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  set (next := at_inst (fn x) st (put id (Some (new_id m base)) locals) cs (b_label b) rest (b_jump b) (allocated m (local_req n) base) fuel).
  set (last := (start os x + length (emitted x))%nat).
  set (done := fun v => BufferedBase.current w md os a how ge (BufferedBase.support w md os a route) [] c inner next last v).
  set (exit := fun (dst : option target) l' v => dst = None /\ l' = next /\ done v).
  assert (Stop : match emitted x with [] => cuts os md (start os x) | _ => false end = false) by (destruct (emitted x); congruence).
  rewrite <- Stop. refine (RootSegment.segment_local route c ge (layout_of md)
    (cuts os md) _ exit last curr _ _ _ curr u _ (rt_refl _ _ _) Here eq_refl Inside _).
  { intros dst l' v j _ [-> [-> Done]] Target. cbn [destination] in Target. subst j. split; [exact End|].
    split; [reflexivity|]. split; [now apply Next|]. left. exists inner. split; [exact Done|]. split.
    - destruct Actual as (z & init & first0 & N & Init & Steps). exists z,init,first0.
      split; [exact N|]. split; [exact Init|]. eapply rt_trans; [exact Steps|now apply OpenLocated.lift_run].
    - exact (Ledger.local w _ _ base n Account (conj (Z.le_trans _ _ _ Low (proj1 Span)) Strict) Pos High). }
  { rewrite Lines. cbn [raction_lines]. destruct (nm_find _ _) as [obj|].
    - assert (Zeros : forall count off, stays_on route (zero_words count off)).
      { induction count; intro off; [intros ? []|apply ins_stays; [discriminate|apply IHcount]]. }
      apply append_stays; [apply Zeros|]. apply append_stays; [apply Zeros|].
      apply append_stays; [repeat (apply ins_stays; [discriminate|]); intros ? []|apply slot_stays].
    - apply ins_stays; [discriminate|intros ? []]. }
  destruct (BufferedBase.lookup _ _ _ _ how _ _ _ Anchor) as (resume & PC & Return).
  rewrite <- PC in Return.
  refine (BufferedSegment.adapter_fragment (BufferedBase.local E w ge) c inner a _ _ _ _ _ _ _ resume (BufferedBase.private_root _ _ _ _ Setup) Return _).
  refine (trace_fragment a inner (layout_of md) curr ge _ _ u done exit Nonempty _ _).
  2: { intros v Done. exists next. split; [exact Run|]. unfold exit. now auto. }
  pose proof (here _ _ _ _ _ _ _ _ State) as Active. destruct Active as (pl & rc & P & R & Image).
  cbn [at_inst lc_frame lf_fn lf_store] in P,R,Image. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
  unfold function_placement in Image. rewrite Plan,Ctx in Image.
  rewrite Lines. refine (initialize_checked a inner _ curr (fn x) (lowered x) (context x) _ _ s u space base id n done
    (bounds_at _ _ _ _ _ _ _ _ State) (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (proj1 (body_frame _ _ _ _ _ Image)) Layout (conj (Z.le_trans _ _ _ Low (proj1 Span)) Strict) High Fresh (proj1 (proj2 Replay)) _).
  intros obj root t v count Storage Payload Shadow final [Installed Zero].
  pose proof (SelectLocalApart.writes_inside _ _ _ _ _ _ _ _ _ _ _ Layout Storage Payload Shadow) as Private.
  assert (Shape : final = set_bytes (bytes final) (set_reg S64 RAX (at_slot s (ls_aux obj)) u)).
  { unfold final,published. rewrite (proj1 Shadow),(proj1 Payload). reflexivity. }
  assert (Map : mapped final = mapped u) by (rewrite Shape; reflexivity).
  assert (FinalBP : get_reg S64 RBP final = stack s - 8) by (rewrite Shape; exact BP).
  destruct Roots as (K & ro & arrays & Heap & [Excluded Homes] & Cells & Wait & [Pages Scanned] & Lock).
  assert (Scan : SelectMap.mapped_slots w (call_machine c) (Track (fun d => K d /\ d <> new_id m base) (handles K)) (lc_mem next) u).
  { eapply SelectAuxCut.grow with (K:=K) (m:=m); [exact (conj Pages Scanned)| |exact (fun _ _ H => H)].
    intros y ob LiveY Found. destruct (old_region m base n (unused_id m base) y ob Found) as [New Ne].
    split; [now split|now exists ob]. }
  assert (Keep : SelectRetained.retained_on w md c next u (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro arrays).
  { refine (BufferedDeclarationGrant.retain w md c curr next u K ro arrays base n Ready _ (local_begin space m base n (Z.le_trans _ _ _ Low (proj1 Span)) Strict Pos High Fresh)
      eq_refl (unused_id m base) Fresh (proj1 (proj2 Replay)) Heap). destruct Fn as [Fn|Nested]; [left; now rewrite <- Fn|now right]. }
  assert (Exclude : SelectRetained.excludes_locals (lc_frame next) (Track (fun d => K d /\ d <> new_id m base) (handles K))).
  { intros y size d InY Eq [InK Different]. cbn [next at_inst lc_frame lf_locals] in Eq. rewrite lookup_put_name in Eq.
    destruct (name_eqb y id); [congruence|exact (Excluded y size d InY Eq InK)]. }
  assert (Older : SelectRetained.suspended_demands w md c next u (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro).
  { destruct Wait as (ls & Waiting & Links). exists ls. split; [|exact Links].
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (links & Chain & _).
    eapply SelectPointerDemand.waiting_move; [exact Chain| | |intros h e Row InH; exact (proj1 InH)|exact Waiting].
    - intros d len _ Found Own. split.
      + exact (proj1 (old_region m base n (unused_id m base) d _ Found)).
      + intros i I. exact (SelectLocalFrame.old_byte _ _ _ _ _ _ Fresh Found eq_refl eq_refl (Own i I)).
    - intros lw cap H. eapply old_home; [apply unused_id|exact H]. }
  assert (NotHidden : ~ SelectRuntime.hidden (SelectRuntime.registered_frame w) (new_id m base)).
  { intro D. destruct (SelectRetained.hidden_at _ _ _ _ _ _ _ _ Heap _ D) as [e F]. now rewrite unused_id in F. }
  assert (Alive : SelectLocalState.live w md c next final) by (eapply advance; try eassumption; reflexivity).
  destruct (BufferedLocalPrivate.after_private w md os a c inner s (fn x) (lowered x) (context x) curr st _ cs _ _ _ _ _ u final _ _ _ _ _ _ _
    Setup Plan Ctx eq_refl eq_refl State Image Layout Storage Map Private
    ltac:(intros r; rewrite Shape; destruct r; reflexivity) ltac:(rewrite Shape; reflexivity) ltac:(rewrite Shape; reflexivity)
    Keep Exclude (Transfer K ro Cells) Older Origins Valid At Scan Lock
    (SelectAuxPrivate.live_headers w md c curr _ _ _ _ Live (here _ _ _ _ _ _ _ _ State) ltac:(discriminate) Plan Ctx) Alive
    (fresh_homes w md c (fn x) _ _ st locals cs (b_label b) ins rest (b_jump b) m fuel s u final K ro id n base obj root
      BP FinalBP Plan Ctx Live Homes Layout Storage Fresh Zero Private)) as [Frame Roots].
  assert (FrameReady : frame_ready next).
  { split; [reflexivity|]. split; [intro No; now elim (Has No)|]. split; [exact Neg|intros; discriminate]. }
  unfold done. constructor; try assumption.
  - unfold FixedSender.backed in *. now rewrite Map.
  - apply (BufferedBase.carry _ _ _ _ how _ _ _ _ Test Facts Anchor),rt_step,BufferedSaved.spill.
    apply (outer_change inner s _ _ (bounds_at _ _ _ _ _ _ _ _ State) Map).
    exact (proj1 (proj2 (private_update _ _ _ _ _ _ _ s st u final Layout Storage (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx)
      Image Private ltac:(intros r; rewrite Shape; destruct r; reflexivity) ltac:(rewrite Shape; reflexivity) ltac:(rewrite Shape; reflexivity)))).
  - auto.
  - left. split; [exact Begin|]. apply running; [exact FrameReady|now exists s|exact Begin].
  - assert (Names : forall y i, In (y,Some i) locals -> lookup y locals = Some (Some i)).
    { destruct Program as (_ & Plain & Reads & Env). intros y i MemberY.
      destruct (proj1 (BufferedEndLocals.names _ _ _ _ _ Valid Plain Reads Env Ready Path) y (Some i) MemberY) as (sz & _ & Found). exact Found. }
    eapply SelectBank.install_spare; [exact Bank|exact (proj1 Pending)|exact Names].
Qed.
