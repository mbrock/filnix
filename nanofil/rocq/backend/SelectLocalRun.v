(** The compiler clears the payload and shadow array before publishing
    the new local in the [[frame]]. The corresponding IR step consumes
    one reservation and leaves the rest for the following declarations. *)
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
From Backend Require SelectLifetime.
Import ListNotations.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Lemma lines_local os md x : fam_local x = true ->
  exists eb k idx id, action x = Instruction O eb k (EPlain idx (PAbi [AInitializeLocal id])) /\
    locals_ok (fn x) (lowered x) (context x) = true /\ resumes os md x = [] /\ emitted x <> [] /\
    emitted x = raction_lines (context x) (eb_label eb) (decimal idx) (AInitializeLocal id).
Proof.
  unfold fam_local. repeat match goal with |- (match ?v with _ => _ end) = _ -> _ => destruct v eqn:?; try discriminate end.
  intro Check. do 4 eexists. split; [reflexivity|]. split; [exact Check|].
  split; [apply SelectALU.no_resumes|]; unfold emitted;
    repeat match goal with H : ?v = _ |- context [?v] => rewrite H end;
    cbn [reinst_lines rpinst_lines flat_map]; rewrite app_nil_r.
  - cbn [raction_lines]. destruct (nm_find _ _) as [obj|]; [|repeat constructor].
    assert (Zeros : forall count off, Forall (fun line => uninterrupted (outside_code (output_lines os)) line = true) (zero_words count off))
      by (induction count; intros; [constructor|constructor; [reflexivity|apply IHcount]]).
    apply Forall_app. split; [apply Zeros|]. apply Forall_app. split; [apply Zeros|].
    unfold slot_store,with_slot. destruct (slot _ _); repeat constructor.
  - split; [|reflexivity]. cbn [raction_lines]. destruct (nm_find _ _); [|discriminate].
    intro Nil. apply app_eq_nil in Nil as [_ Nil]. apply app_eq_nil in Nil as [_ Nil]. discriminate.
Qed.

(** The next cut records the address that the frame reserved for the
    local. A caller can use its bounds without replaying the stores. *)
Theorem run_local_with {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  force_pieces (module_code_allocated md) = Some os -> SelectRuntime.origin_links w rt ->
  forall x c l pc u, fam_local x = true -> site os md x l pc -> cuts os md pc = true -> reaches route c pc u ->
  inv_by w md os a ge allow_locals route c l pc u ->
  forall post : function_call -> lconfig -> nat -> machine -> Prop,
  (forall base n r j v, fst (SelectRuntime.local_space w) <= base < snd (SelectRuntime.local_space w) ->
    0 <= n -> base+n <= snd (SelectRuntime.local_space w) -> lc_mem r = allocated (lc_mem l) (local_req n) base ->
    rep os md (inv_by w md os a ge allow_locals route) c r j v -> post c r j v) ->
  run_by route (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) (cuts os md) post c false l pc u.
Proof.
  intros Built Origins x c l pc u Ok Site Cut Machine Inv postcondition RecordLocal.
  destruct (lines_local os md _ Ok) as (eb & k & idx & id & Act & Check & Empty & Nonempty & Lines).
  destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & _ & Neg & _) & State & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & [End Begin] & Next).
  change (fuel < 0) in Neg.
  destruct (local_source _ _ _ One Pick) as (n & lead & trail & Code & Lead & Trail).
  set (tail := trail ++ extra). assert (Skip : prepared_insts tail = []) by (unfold prepared_insts,tail in *; now rewrite flat_map_app,Trail,Extra).
  set (ins := lead ++ LocalAlloc id n :: tail ++ rest).
  assert (Source : source g ++ extra ++ rest = ins) by (unfold ins,tail; rewrite Code,<- !app_assoc; reflexivity).
  rewrite Source in State,Body,Inv |- *.
  destruct (item_facts _ _ (proj1 Site)) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  destruct Inv as [Ready Outside Origin Path Replay Back _ Roots Program Live Bank].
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
  destruct (grant w md ge c (fn x) st locals cs (b_label b) (b_jump b) lead tail rest m fuel u id n base
    Program Ready Path Replay Lead Skip (proj1 Pending) Pos Room) as (Fresh & Remaining & Run & Reached & Replayed & Transfer).
  set (curr := at_inst (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  set (next := at_inst (fn x) st (put id (Some (new_id m base)) locals) cs (b_label b) rest (b_jump b) (allocated m (local_req n) base) fuel).
  set (last := (start os x + length (emitted x))%nat).
  set (done := fun v => inv_by w md os a ge allow_locals route c next last v).
  set (exit := fun (dst : option target) l' v => dst = None /\ l' = next /\ done v).
  assert (Stop : match emitted x with [] => cuts os md (start os x) | _ => false end = false) by (destruct (emitted x); congruence).
  rewrite <- Stop. refine (segment_local route c ge (layout_of md)
    (cuts os md) _ exit last curr _ _ _ curr u _ (rt_refl _ _ _) Here eq_refl Inside _).
  { intros dst l' v j _ [-> [-> Done]] Target. cbn [destination] in Target. subst j. split; [exact End|].
    refine (RecordLocal base n next last v (conj (Z.le_trans _ _ _ Low (proj1 Span)) Strict) Pos High eq_refl _).
    split; [now apply Next|exact Done]. }
  { rewrite Lines. cbn [raction_lines]. destruct (nm_find _ _) as [obj|].
    - assert (Zeros : forall count off, stays_on route (zero_words count off)).
      { induction count; intro off; [intros ? []|apply ins_stays; [discriminate|apply IHcount]]. }
      apply append_stays; [apply Zeros|]. apply append_stays; [apply Zeros|].
      apply append_stays; [repeat (apply ins_stays; [discriminate|]); intros ? []|apply slot_stays].
    - apply ins_stays; [discriminate|intros ? []]. }
  refine (trace_fragment a c (layout_of md) curr ge _ _ u done exit Nonempty _ _).
  2: { intros v Done. exists next. split; [exact Run|]. unfold exit. now auto. }
  pose proof (here _ _ _ _ _ _ _ _ State) as Active. destruct Active as (pl & rc & P & R & Image).
  cbn [at_inst lc_frame lf_fn lf_store] in P,R,Image. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
  unfold function_placement in Image. rewrite Plan,Ctx in Image.
  rewrite Lines. refine (initialize_checked a c _ curr (fn x) (lowered x) (context x) _ _ s u space base id n done
    (bounds_at _ _ _ _ _ _ _ _ State) (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) (proj1 (body_frame _ _ _ _ _ Image)) Layout (conj (Z.le_trans _ _ _ Low (proj1 Span)) Strict) High Fresh (proj1 (proj2 Replay)) _).
  intros obj root t v count Storage Payload Shadow final [Installed Zero].
  pose proof (SelectLocalApart.writes_inside _ _ _ _ _ _ _ _ _ _ _ Layout Storage Payload Shadow) as Private.
  assert (Shape : final = set_bytes (bytes final) (set_reg S64 RAX (at_slot s (ls_aux obj)) u)).
  { unfold final,published. rewrite (proj1 Shadow),(proj1 Payload). reflexivity. }
  assert (Map : mapped final = mapped u) by (rewrite Shape; reflexivity).
  assert (FinalBP : get_reg S64 RBP final = stack s - 8) by (rewrite Shape; exact BP).
  destruct Roots as (K & ro & arrays & Heap & [Excluded Homes] & Cells & Wait & [Pages Scanned] & Lock).
  assert (Scan : SelectMap.mapped_slots w (call_machine c) (Track (fun d => K d /\ d <> new_id m base) (handles K)) (lc_mem next) u).
  { eapply SelectAuxCut.grow with (K:=K) (m:=m); [exact (conj Pages Scanned)| |intros; assumption].
    intros y ob LiveY Found. destruct (old_region m base n (unused_id m base) y ob Found) as [New Ne].
    split; [now split|now exists ob]. }
  assert (Keep : SelectRetained.retained_on w md c next u (Track (fun d => K d /\ d <> new_id m base) (handles K)) ro arrays).
  { refine (retain_local w md c curr next u K ro arrays base n Ready _ (local_begin space m base n (Z.le_trans _ _ _ Low (proj1 Span)) Strict Pos High Fresh)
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
  destruct (after_private w md os a c s (fn x) (lowered x) (context x) curr st _ cs _ _ _ _ _ u final _ _ _ _ _ _ _
    Ready Plan Ctx eq_refl eq_refl State Image Layout Storage Map Private
    ltac:(intros r; rewrite Shape; destruct r; reflexivity) ltac:(rewrite Shape; reflexivity) ltac:(rewrite Shape; reflexivity)
    Keep Exclude (Transfer K ro Cells) Older Origins Valid At Scan Lock
    (SelectAuxPrivate.live_headers w md c curr _ _ _ _ Live (here _ _ _ _ _ _ _ _ State) ltac:(discriminate) Plan Ctx) Alive
    (fresh_homes w md c (fn x) _ _ st locals cs (b_label b) ins rest (b_jump b) m fuel s u final K ro id n base obj root
      BP FinalBP Plan Ctx Live Homes Layout Storage Fresh Zero Private)) as [Frame Roots].
  unfold done. constructor; try assumption.
  - unfold backed. now rewrite Map.
  - apply running; [|now exists s|exact Begin]. split; [reflexivity|]. split; [intro No; now elim (Has No)|]. split; [exact Neg|intros; discriminate].
  - assert (Names : forall y i, In (y,Some i) locals -> lookup y locals = Some (Some i)).
    { destruct Program as (_ & Plain & Reads & Env). intros y i MemberY.
      destruct (proj1 (SelectLifetime.reached_names _ _ _ _ _ Valid Plain Reads Env Ready Path) y (Some i) MemberY) as (sz & _ & Found). exact Found. }
    unfold balance in *. destruct allow_locals.
    + eapply SelectBank.install_spare; [exact Bank|exact (proj1 Pending)|exact Names].
    + destruct Bank as [OlderEmpty Bank]. split; [exact OlderEmpty|]. intros HighSpace Stable size Nonneg RoomAtEntry.
      apply SelectBank.install_frame; [exact (Bank HighSpace Stable size Nonneg RoomAtEntry)|exact (proj1 Pending)|exact Names].
Qed.

Corollary run_local_by {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  force_pieces (module_code_allocated md) = Some os -> linked_family_by w md os a ge allow_locals route (result:=result) fam_local.
Proof.
  intros Built Origins x c l pc u Ok Site Cut Machine Inv.
  exact (run_local_with w md os a ge route Built Origins x c l pc u Ok Site Cut Machine Inv _
    (fun _ _ _ _ _ _ _ _ _ State => State)).
Qed.

Theorem run_local {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs :
  force_pieces (module_code_allocated md) = Some os -> linked_family w md os a ge allow_locals hs (result:=result) fam_local.
Proof. exact (run_local_by w md os a ge (FileRun a hs)). Qed.
End CallerMode.
