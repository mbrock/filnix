(** Which instructions still need a selection proof after validation?
    The validator settles the classes and destinations. The allocator
    supplies each live operand. Together these facts settle pointer
    copies, pointer arithmetic, address extraction, integer choices,
    comparisons, shifts, division and extensions. They also cover
    arithmetic, square roots and bit casts on singles and doubles,
    conversions to integers and the moves on every branch.
    The entry check covers local initialization and bounds the frame
    offsets that heap allocations, integer copies and [[poll]]s need.
    Once the encoder succeeds, conversions from integers and integer
    arithmetic need no further check, even when the emitter folds
    arithmetic into a comparison. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Walk Invariant Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit Regs Amd64StaticUsesLines
  Amd64Survives Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies SelectJumpInput
  SelectDischarge SelectValidExit.
From Backend Require Amd64Frame Amd64Word SelectBodyEntry.
From Backend Require SelectLayout SelectWindows SelectLocalSource SelectLocalPrefix SelectLocalInit SelectInvoke Amd64FullCheck.
From Backend Require Gimso Encode SelectEntryStructure SelectParameters SelectPairForms SelectBinaryItems.
From Backend Require Amd64Setjmp SelectVariadicInputs SelectPointerItems SelectPointerStoreItems.
From Backend Require SelectGetterSource SelectAllocItems SelectIntToFloatItems SelectFloatItems SelectCursorItems SelectSpanItems.
From Backend Require SelectConsumeSource SelectInvokeFamily SelectDispatchFamily.
From Backend Require SelectGetterConverse SelectForwardSource SelectLoadItems SelectStoreItems SelectPlainItems SelectPlainWide SelectPlainRest.
From Backend Require Located LocatedLive SelectOrigin SelectPollStep SelectPollLayout SelectFused
  SelectDataChecks SelectUnreachable SelectBranchChecks SelectFusedChecks
  SelectPairChecks SelectChoiceItems SelectCopyItems SelectCompareItems SelectObligations
  SelectPointerCopyItems SelectAdjustItems SelectExtendItems SelectShiftItems
  SelectAddressItems SelectItopItems SelectDivideItems SelectNegItems SelectSignItems SelectParityItems
  SelectTruncateItems SelectPhiChecks SelectPhiHomes SelectMoveChecked SelectPhiMoves SelectConstPhi.
Import ListNotations.
Local Open Scope string_scope.

Lemma found f l : Validate.mem l (labels f) = true -> exists b, find_block l (fn_blocks f) = Some b.
Proof.
  unfold labels. induction (fn_blocks f) as [|b bs IH]; [discriminate|]. cbn [find_block].
  destruct (name_eqb (b_label b) l) eqn:E; [intros; eexists; reflexivity|].
  cbn [Validate.mem map existsb]. rewrite name_eqb_sym,E. exact IH.
Qed.

(** Even when the emitter folds a comparison into a branch, it keeps
    both targets and their poll flags. Unique labels let us recover
    the source block that the poll check will look up. *)
Lemma polling md sy f pl eb l : valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> In eb (allocated_blocks pl) ->
  In (Poll l) (ejump_targets (eb_jump eb)) -> Located.polls_into f (eb_label eb) l = true.
Proof.
  intros V M Low Block Edge.
  destruct (SelectOrigin.block_source _ _ _ _ Low Block) as (b & gs & B & Label & _ & _ & _ & Targets & _).
  destruct (LocatedLive.facts _ _ V M) as (_ & _ & _ & _ & Unique & _).
  destruct (found f (eb_label eb) ltac:(apply mem_in; rewrite <- Label; now apply in_map)) as (src & At).
  rewrite <- (find_block_unique _ _ _ _ Unique At B Label) in At.
  unfold Located.polls_into. rewrite At. apply existsb_exists. exists (Poll l).
  split; [now rewrite Targets in Edge|apply name_eqb_refl].
Qed.

(** Each [[phi]] reads a value on the incoming edge. If the scheduler
    emits no moves, all those values are already in place. Otherwise
    the distinct destinations let us check the entire schedule at once. *)
Lemma edge md x eb (fits : Amd64Frame.frame_encodable (rc_cx (context x))) t tag :
  valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> In t (ejump_targets (eb_jump eb)) ->
  match t with
  | To l => simple_edge x eb t tag = true \/
      exists b, find_block l (fn_blocks (fn x)) = Some b /\ b_phis b <> [] /\
        let lines := redge_moves (context x) (eb_label eb) t tag in
        lines <> [] /\ forallb (uninterrupted (fun _ => false)) lines = true /\
        SelectPhiMoves.edge_ok (placement_of x) (context x) (eb_label eb) (b_phis b) lines = true
  | Poll l => SelectPollStep.accepts_edge x (eb_label eb) l tag = true end.
Proof.
  intros V M Low C Block Edge.
  destruct (SelectPhiChecks.ordinary md x V M Low C eb t tag Block Edge) as (b & B & S & R & Lines).
  pose proof (SelectPhiChecks.zero md x V M Low C eb t tag b Block Edge B) as Empty.
  pose proof (SelectPhiHomes.destinations _ _ _ _ _ V M Low C (proj1 (find_block_in _ _ _ B)) (eb_label eb)) as D.
  assert (OK : SelectPhiMoves.edge_ok (placement_of x) (context x) (eb_label eb) (b_phis b)
    (redge_moves (context x) (eb_label eb) (To (edge_label t)) tag) = true).
  { unfold SelectPhiMoves.edge_ok,placement_of. apply orb_true_iff. right. rewrite Lines,S.
    exact (SelectMoveChecked.schedule _ _ _ S R D). }
  destruct t as [l|l]; cbn [edge_label] in B,Empty,Lines,OK.
  - destruct (redge_moves (context x) (eb_label eb) (To l) tag) eqn:E.
    + left. unfold simple_edge. cbn [edge_label]. rewrite B,E. now apply Empty.
    + right. exists b. split; [exact B|]. split; [intro Nil; rewrite Nil in Lines; discriminate|].
      cbn zeta. split; [discriminate|]. split; [|exact OK].
      rewrite Lines. apply (SelectBranchChecks.moves (fun _ => false)). reflexivity.
  - unfold SelectPollStep.accepts_edge. cbn zeta.
    rewrite B,(polling _ _ _ _ _ _ V M Low Block Edge),(SelectPollLayout.emitted _ _ _ _ _ _ _ V M Low C Block Edge fits).
    destruct (redge_moves _ _ _ _); [now apply Empty|exact OK].
Qed.

Lemma arm md x eb (fits : Amd64Frame.frame_encodable (rc_cx (context x))) t tag :
  valid md = Some true -> In (IFunc (fn x)) md ->
  lower_function (module_symbols md) (fn x) = Some (lowered x) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  In eb (allocated_blocks (lowered x)) -> In t (ejump_targets (eb_jump eb)) ->
  checked_edge x eb t tag = true.
Proof.
  intros V M Low C B E. pose proof (edge md x eb fits t tag V M Low C B E) as OK.
  unfold checked_edge. apply orb_true_iff. destruct t; [|now right].
  destruct OK as [Simple|(b & Found & _ & _ & _ & Moves)]; [now left|].
  right. rewrite Found. apply orb_true_iff. now right.
Qed.

Section File.
Context (borrowed enabled : bool) (md : Syntax.module).
Let check := family_with borrowed enabled md.

(** Both the ordinary entry and the private body of a variadic function
    subtract the frame size from the stack pointer. Either entry check
    bounds this immediate before we consider any branch. *)
Lemma entry_frame i f pl rc : check (Item i f pl rc Entry) = true ->
  Amd64Frame.frame_encodable (rc_cx rc).
Proof.
  intro OK. destruct (entry_forms md borrowed enabled i f pl rc Entry OK (or_introl eq_refl)) as [Fixed|Body].
  - destruct (entry_spec _ _ _ Fixed) as (b & bs & im & _ & _ & _ & _ & _ & _ & _ & Fit & _).
    apply Amd64Word.fits_signed_iff in Fit. exact (Z.lt_le_incl _ _ (proj2 Fit)).
  - destruct (SelectBodyEntry.body_spec _ _ _ Body) as (b & bs & im & rs & _ & _ & _ & _ & _ & _ & _ & _ & Fit & _).
    apply Amd64Word.fits_signed_iff in Fit. exact (Z.lt_le_incl _ _ (proj2 Fit)).
Qed.

Definition rest rc j := match j with
  | EJumpLetCmp _ h o args _ _ _ _ _ => SelectPairChecks.remaining rc h o args
  | EJumpPlain (PReturnBuffer _) => False
  | _ => True end.

(** The current family has no rule for a return through a buffer.
    No choice of entry policy changes this rejection. *)
Lemma buffer i f pl rc n eb ws : eb_jump eb = EJumpPlain (PReturnBuffer ws) ->
  check (Item i f pl rc (Terminator n eb)) = false.
Proof.
  destruct eb as [label phis ops j]. cbn [eb_jump]. intros ->. reflexivity.
Qed.

Lemma selected x : fam_return x = true \/ fam_jump x = true \/ fam_branch x = true \/
  fam_data x = true \/ SelectUnreachable.fam_unreachable x = true -> check x = true.
Proof.
  unfold check,family_with. intros [H|[H|[H|[H|H]]]]; rewrite H; repeat rewrite orb_true_r; reflexivity.
Qed.

Lemma terminator i f pl rc n eb : let sy := module_symbols md in valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> nth_error (allocated_blocks pl) n = Some eb ->
  Amd64Frame.frame_encodable (rc_cx rc) ->
  let x := Item i f pl rc (Terminator n eb) in rest rc (eb_jump eb) -> check x = true.
Proof.
  intros sy V M Low C B Fits x Need.
  pose proof (arm md x eb Fits) as Arm. pose proof (nth_error_In _ _ B) as Block.
  destruct (eb_jump eb) as [j|c k q y t u|q h o args c k y t u] eqn:J.
  3: {
    destruct (SelectPairChecks.checks md sy i f pl rc n eb q h o args c k y t u V M Low C B J)
      as (Width & [code Cond] & Ghost & Run & Yes & No & [Pair _]).
    specialize (Pair Need). fold x in Ghost,Run,Pair.
    pose proof (Arm t "t" V M Low C Block (or_introl eq_refl)) as TrueEdge.
    pose proof (Arm u "f" V M Low C Block (or_intror (or_introl eq_refl))) as FalseEdge.
    assert (OK : SelectPair.fam_pair checked_edge x = true).
    { unfold SelectPair.fam_pair. change (action x) with (Terminator n eb). cbn iota. rewrite J.
      destruct Width as [->| ->]; unfold SelectPair.accepts_pair; rewrite Cond; fold (placement_of x);
        change (fn x) with f; change (context x) with rc; now rewrite Ghost,Pair,TrueEdge,FalseEdge,Run. }
    unfold check,family_with. rewrite OK,orb_true_r. reflexivity. }
  2: {
    destruct (SelectFusedChecks.checks md sy i f pl rc n eb c k q y t u V M Low C B J)
      as (Width & [code Cond] & Ghost & Left & Right & Run & Yes & No).
    fold x in Ghost,Left,Right,Run.
    pose proof (Arm t "t" V M Low C Block (or_introl eq_refl)) as TrueEdge.
    pose proof (Arm u "f" V M Low C Block (or_intror (or_introl eq_refl))) as FalseEdge.
    assert (OK : fam_fused x = true).
    { unfold fam_fused. change (action x) with (Terminator n eb). cbn iota. rewrite J.
      destruct Width as [->| ->]; unfold fused_ok; rewrite Cond; cbn [SelectCompare.int_class];
        change (fn x) with f; now rewrite Ghost,Left,Right,TrueEdge,FalseEdge,Run. }
    unfold check,family_with. rewrite OK,orb_true_r. reflexivity. }
  clear B. rename Block into B.
  destruct (SelectJumpInput.origin md sy x V M Low C eb j B J) as (src & Eq & Protocol & Good & Use).
  change (fn x) with f in *. change (lowered x) with pl in *. subst j.
  destruct src as [t|v t u|v|vs| |].
  - pose proof (edge md x eb Fits t "j" V M Low C B ltac:(rewrite J; now left)) as OK.
    destruct t as [l|l].
    + destruct OK as [Simple|(b & Found & Phis & Active & Safe & Moves)].
      { apply selected. right. left. unfold fam_jump. change (action x) with (Terminator n eb). cbn iota.
        rewrite J. exact Simple. }
      assert (Goto : SelectConstPhi.fam_goto_phi x = true).
      { unfold SelectConstPhi.fam_goto_phi. change (action x) with (Terminator n eb). cbn iota.
        rewrite J. cbn [lower_jump]. rewrite Found. destruct (b_phis b) eqn:Ps; [contradiction|].
        unfold SelectConstPhi.goto_edge. cbn zeta. rewrite <- Ps in Moves. unfold placement_of in Moves.
        rewrite Moves. unfold SelectFused.no_calls,SelectFused.allowed_calls,emitted.
        cbn [x action context lowered]. rewrite J. cbn [lower_jump rejump_lines rpjump_lines].
        change (context x) with rc in Safe,Active. unfold rselected_edge,redge.
        destruct (redge_moves rc (eb_label eb) (To l) "j"); [contradiction|].
        destruct (to_next _ _); [exact Safe|]. now rewrite forallb_app,Safe. }
      unfold check,family_with. rewrite Goto. repeat rewrite orb_true_r. reflexivity.
    + assert (PollOK : SelectPollStep.accepts x = true).
      { unfold SelectPollStep.accepts. change (action x) with (Terminator n eb). cbn iota. rewrite J.
        cbn [lower_jump]. rewrite OK. unfold SelectFused.runtime_only,SelectFused.allowed_calls,emitted.
        cbn [x action context lowered]. rewrite J. cbn [lower_jump rejump_lines rpjump_lines].
        unfold rselected_edge,redge. destruct (to_next _ _); rewrite ?forallb_app, SelectBranchChecks.edge; reflexivity. }
      unfold check,family_with. rewrite PollOK,orb_true_r. reflexivity.
  - cbn [valid_jump] in Good. rewrite !andb_true_iff in Good. destruct Good as [[Test Target] Other].
    specialize (Use v W (incl_refl _) Test). apply selected. right. right. left.
    unfold fam_branch. change (action x) with (Terminator n eb). cbn iota.
    change (integer_source x W v = true) in Use. rewrite J. cbn [lower_jump].
    rewrite Use,(Arm t "t" V M Low C B (or_introl eq_refl)),
      (Arm u "f" V M Low C B (or_intror (or_introl eq_refl))).
    exact (SelectBranchChecks.runtime i f pl rc n eb v t u J).
  - cbn [valid_jump] in Good. destruct (fn_ret f) as [k| |ks|] eqn:R; try discriminate.
    + specialize (Use v k (incl_refl _) Good). apply selected. left. unfold fam_return.
      change (action x) with (Terminator n eb). cbn iota. rewrite J. unfold exit_ok,wide_exit.
      change (fn x) with f. rewrite R. destruct k; try discriminate; injection Protocol as Ret;
        rewrite <- Ret; apply orb_true_iff; [left|left|left|right|right]; exact Use.
    + injection Protocol as Ret. rewrite <- Ret in J. apply selected. right. right. right. left.
      exact (SelectDataChecks.checked sy i f pl rc n eb v C B J R (Use v P (incl_refl _) Good)).
  - assert (Tuple : exists ks, fn_ret f = RTuple ks).
    { cbn [valid_jump] in Good. destruct (fn_ret f); try discriminate. now eexists. }
    destruct Tuple as [ks R]. rewrite R in Protocol,J,Need.
    pose proof (lanes md x ks vs _ V M R Protocol Good Use) as Wide.
    apply selected. left. unfold fam_return. change (action x) with (Terminator n eb). cbn iota. rewrite J.
    apply orb_true_iff. right. destruct (lower_jump (RTuple ks) _ _); exact Wide || contradiction.
  - cbn [valid_jump] in Good. destruct (fn_ret f) eqn:R; try discriminate. injection Protocol as Ret.
    apply selected. left. unfold fam_return. change (action x) with (Terminator n eb). cbn iota. rewrite J.
    unfold exit_ok. change (fn x) with f. now rewrite R, <- Ret.
  - apply selected. right. right. right. right. exact (unreachable md sy i f pl rc n eb V M Low C B J).
Qed.

(** The entry check has already set aside space for every local.
    It also counts their declarations in the first block. We trace
    each initialization back to its declaration to rule out a second
    allocation in a later block. *)
Lemma initialize x n eb off idx id : valid md = Some true -> In x (items md) ->
  check (Item (index x) (fn x) (lowered x) (context x) Entry) = true ->
  action x = Instruction n eb off (EPlain idx (PAbi [AInitializeLocal id])) -> check x = true.
Proof.
  intros V Here EntryOK Act.
  assert (Local : SelectLocalInit.fam_local x = true).
  { unfold SelectLocalInit.fam_local. rewrite Act.
    apply item_origin in Here as (i & f & pl & rc & At & _ & L & _ & Here).
    apply SelectObligations.actions in Here as (a & -> & Need). cbn [action] in Act. subst a.
    destruct Need as [E|[[_ E]|(j & block & B & [[_ E]|[(k & op & Op & E)|E]])]]; try discriminate.
    injection E as <- <- <- <-.
    destruct (SelectFusedChecks.missing _ _ _ _ _ _ V (nth_error_In _ _ At) L B)
      as (b & gs & Pos & (_ & _ & Src & Code & _ & _ & Groups) & _).
    apply nth_error_In in Op. rewrite Code in Op.
    pose proof (SelectWindows.intervals_cover _ Groups) as Cover.
    assert (Decl : exists size, In (id,size) (SelectLocalPrefix.declarations (b_insts b))).
    { assert (Raw : exists size, In (LocalAlloc id size) (prepared_insts (flat_map SelectLayout.source gs))).
      { clear -Cover Op. induction Cover as [|xs y rest ys Chunk More IH]; [contradiction|].
        destruct Op as [->|H].
        - destruct (SelectLocalSource.local_chunk _ _ _ Chunk) as [size ->]. exists size. now left.
        - destruct (IH H) as [size InTail]. exists size. apply in_or_app. now right. }
      destruct Raw as [size InRaw]. apply in_flat_map in InRaw as (raw & Member & Prep).
      assert (Eq : prepared_check raw = LocalAlloc id size) by
        (destruct raw; try contradiction; destruct Prep as [Eq|[]]; exact Eq).
      destruct (Amd64FullCheck.prepared_cases raw) as [Same|(q & lo & hi & r & al & vs & Full & _)]; [|congruence].
      rewrite Same in Eq. subst raw. exists size. apply in_flat_map. exists (LocalAlloc id size).
      split; [rewrite Src; apply in_or_app; now left|now left]. }
    destruct Decl as [size Decl].
    assert (Objects : In (id,size) (local_objects f)) by (apply in_flat_map; exists b; split; [eapply nth_error_In; exact Pos|exact Decl]).
    assert (Layout : SelectLocalInit.locals_ok f pl rc = true).
    { destruct (entry_forms md borrowed enabled i f pl rc Entry EntryOK (or_introl eq_refl)) as [Fixed|Body].
      - destruct (entry_spec _ _ _ Fixed) as (first & bs & im & _ & _ & Test & _).
        unfold SelectInvoke.no_local_objects in Test. destruct (local_objects f); [contradiction|exact Test].
      - destruct (SelectBodyEntry.body_spec _ _ _ Body) as (first & bs & im & rs & _ & _ & [Test _] & _).
        unfold SelectInvoke.no_local_objects in Test. destruct (local_objects f); [contradiction|exact Test]. }
    destruct n as [|j]; [exact Layout|].
    apply andb_true_iff in Layout as [Once _]. destruct (fn_blocks f) as [|first bs] eqn:Blocks; [discriminate|].
    destruct (SelectLocalPrefix.entry_only _ _ _ Once Blocks) as [Only _].
    unfold local_objects in Only. rewrite Blocks in Only. cbn [flat_map] in Only.
    assert (Empty : flat_map (fun t => SelectLocalPrefix.declarations (b_insts t)) bs = []).
    { apply (app_inv_head (SelectLocalPrefix.declarations (b_insts first))). now rewrite app_nil_r. }
    assert (Later : In (id,size) (flat_map (fun t => SelectLocalPrefix.declarations (b_insts t)) bs))
      by (apply in_flat_map; exists b; split; [exact (nth_error_In bs j Pos)|exact Decl]).
    now rewrite Empty in Later. }
  unfold check,family_with. rewrite Local. repeat rewrite orb_true_r. reflexivity.
Qed.

(** Validation and encoding suffice for these instructions once the
    function meets its entry convention. None needs a symbol lookup. *)
Definition simple_instruction op := match op with
  | EPlain _ (PAbi [AInitializeLocal _]) => true
  | EPlain _ (PInst (FPlain (Flight _ (Copy | Add | Sub) _ _))) => true
  | EPlain _ (PInst (FPlain (Let _ k o _))) => SelectPlainItems.simple k o
  | _ => false end.

Lemma instruction os pad obj x n eb off op : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> In x (items md) ->
  check (Item (index x) (fn x) (lowered x) (context x) Entry) = true ->
  action x = Instruction n eb off op -> simple_instruction op = true -> check x = true.
Proof.
  intros V Built Enc Here EntryOK Act Simple.
  pose proof (entry_frame _ _ _ _ EntryOK) as Frame.
  destruct op as [idx [[i| | |]|acts]|]; try discriminate.
  2: { destruct acts as [|a tail]; [discriminate|]. destruct a; try discriminate.
       destruct tail; [|discriminate].
       eapply initialize; [exact V|exact Here|exact EntryOK|exact Act]. }
  destruct i; try discriminate.
  2: { match type of Simple with context [Flight _ ?o _ _] => destruct o end; try discriminate.
       all: try solve [eapply SelectAdjustItems.enumerated; [exact V|exact Built|exact Here|exact Act|exact Frame|auto]].
       eapply SelectPointerCopyItems.enumerated; [exact V|exact Built|exact Here|exact Act]. }
  match type of Simple with context [Let _ _ ?o _] => destruct o end; try discriminate.
  all: try solve [eapply SelectSpanItems.selected; [exact V|exact Built|exact Here|exact Act]].
  all: try solve [eapply SelectAllocItems.enumerated; [exact V|exact Built|exact Here|exact Act|exact Frame]].
  all: try solve [eapply SelectFloatItems.enumerated; [exact V|exact Built|exact Here|exact Act|exact Simple]].
  all: try solve [eapply SelectDivideItems.enumerated; [exact V|exact Built|exact Here|exact Act|discriminate|discriminate]].
  all: try solve [eapply SelectShiftItems.enumerated; [exact V|exact Built|exact Here|exact Act|discriminate]].
  all: try solve [match type of Simple with context [Let _ ?k _ _] => destruct k end; try discriminate;
    solve [eapply SelectSignItems.enumerated; [exact V|exact Built|exact Here|exact Act|auto|auto 6]
          |eapply SelectBinaryItems.enumerated; [exact V|exact Built|exact Enc|exact Here|exact Act|auto|reflexivity|discriminate]
          |eapply SelectDivideItems.enumerated; [exact V|exact Built|exact Here|exact Act|discriminate|auto]
          |eapply SelectNegItems.enumerated; [exact V|exact Built|exact Here|exact Act|auto]
          |eapply SelectCopyItems.enumerated; [exact V|exact Built|exact Here|exact Act|exact Frame|auto]]].
  { eapply SelectAddressItems.enumerated; [exact V|exact Built|exact Here|exact Act]. }
  { exfalso. eapply SelectItopItems.excluded; [exact V|exact Built|exact Here|exact Act]. }
  { pose proof (SelectChoiceItems.enumerated _ _ _ _ _ _ _ _ _ _ V Built Here Act) as H.
    unfold check,family_with. rewrite H. repeat rewrite orb_true_r. reflexivity. }
  { match type of Simple with context [Cmp _ ?k] => destruct k end; try discriminate;
      solve [eapply SelectCompareItems.enumerated; [exact V|exact Built|exact Here|exact Act|auto]
            |eapply SelectParityItems.enumerated; [exact V|exact Built|exact Here|exact Act|auto]]. }
  { eapply SelectExtendItems.enumerated; [exact V|exact Built|exact Here|exact Act]. }
  { eapply SelectTruncateItems.enumerated; [exact V|exact Built|exact Here|exact Act|].
    match type of Simple with context [FloatToInt ?k _] => destruct k end; discriminate || auto. }
  eapply SelectIntToFloatItems.enumerated; [exact V|exact Built|exact Enc|exact Here|exact Act|].
  match type of Simple with context [Let _ ?k _ _] => destruct k end; discriminate || auto.
Qed.

(** A heap access can also match a local access or a load that traps
    on a null pointer. We reduce scalar and pointer loads and stores
    without discarding the other ways to select the same instruction. *)
Definition access x := SelectLoadItems.residual x || SelectPointerItems.residual x ||
  SelectStoreItems.residual x || SelectCasForm.fam_cas x || SelectNullLoad.fam_null_load x ||
  SelectTouch.fam_touch x || SelectLocalForm.fam_local_access x ||
  SelectPointerStoreItems.residual SelectPointerStoreItems.Clear x ||
  SelectPointerStoreItems.residual SelectPointerStoreItems.VariableStore x ||
  SelectPointerStoreItems.residual SelectPointerStoreItems.Atomic x.

(** A plain [Let] can fail selection only when it converts an
    extended literal. The literal needs no slot, so the entry check
    cannot rule it out by inspecting the temporary homes. Among the
    other plain instructions, only four fixed-register operations
    lack a machine step.

    The module accounts for every [[getter]] in one scan of the final
    IR. A load or store that reuses an earlier [[check]] still needs
    the right access width. The compiler identifies the pointer, but
    we must check that its two words still hold the original values.
    Taking a snapshot needs no further check. We check variadic
    reads once in the IR, before the allocator places the cursor.

    For a named call or a call through a pointer we recover the IR
    arguments and result. The allocator supplies their locations.
    The remaining checks concern the calling convention, the caller's
    local objects, the possible targets and where the caller resumes. *)
Definition residual x := match action x with
  | Instruction _ _ _ (EPlain _ (PInst (FPlain (Let _ k o args)))) => SelectPlainWide.literal k o args = false
  | Instruction _ _ _ (EPlain _ (PInst (FPlain inst))) => SelectPlainRest.other inst = true
  | Instruction _ _ _ (EPlain _ (PInst (FFused _ _)) | EFlightFused _ _ _ _ _ _ _ _) => access x = true
  | Instruction _ _ _ (EPlain _ (PInst (FReused _))) => SelectForwardSource.residual x = true
  | Instruction n eb pos (EPlain _ (PAbi acts)) =>
      match SelectInvokeFamily.find acts with
      | Some (t,_,_) => SelectInvokeFamily.residual borrowed enabled md x n eb pos t
      | None => match acts with
        | AOrigin :: AReserveResult _ :: ADispatch ptr sig _ _ _ _ _ _ _ :: _ =>
            SelectDispatchFamily.residual borrowed md x n eb pos ptr sig
        | [AOrigin; AGetter _ _] | [ASnapshotCursor _ _] | [AOrigin; AConsumeVa _ _ _ _] => True
        | _ => check x = true end
      end
  | _ => check x = true end.

Lemma reduction os pad obj i f pl rc n eb pos op : valid md = Some true ->
  force_pieces (module_code_allocated md) = Some os -> Encode.encode_lines pad (output_lines os) = inl obj ->
  SelectGetterSource.covered md = true -> SelectConsumeSource.ready f -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  check (Item i f pl rc Entry) = true -> In eb (allocated_blocks pl) -> In op (eb_insts eb) ->
  let x := Item i f pl rc (Instruction n eb pos op) in In x (items md) -> (check x = true <-> residual x).
Proof.
  intros V Built Enc Globals Cursors M Low C EntryOK B Op x Member.
  assert (Load : SelectLoadForm.fam_load x = SelectLoadItems.residual x).
  { apply Bool.eq_true_iff_eq. exact (SelectLoadItems.encoded _ _ _ _ _ V Built Enc Member). }
  assert (Pointer : SelectPointerForm.fam_pointer_load x = SelectPointerItems.residual x).
  { apply Bool.eq_true_iff_eq. exact (SelectPointerItems.encoded _ _ _ _ _ V Built Enc Member). }
  assert (Store : SelectStoreForm.fam_store x = SelectStoreItems.residual x).
  { apply Bool.eq_true_iff_eq. exact (SelectStoreItems.encoded _ _ _ _ _ V Built Enc Member). }
  pose proof (fun k => SelectPointerStoreItems.encoded md os pad obj x k V Built Enc Member) as Write.
  destruct op as [idx [[inst| | |]|acts]|]; try reflexivity.
  { pose proof (SelectPlainRest.reduction borrowed enabled md os x n eb pos idx inst
      V Built Member eq_refl (entry_frame _ _ _ _ EntryOK)) as Other.
    destruct inst; try solve [unfold check; rewrite Other; reflexivity].
    change (check x = true <-> SelectPlainWide.literal k o args = false).
    pose proof (SelectPlainWide.remaining borrowed enabled md os pad obj x n eb pos idx d k o args
      V Built Enc Member EntryOK eq_refl) as Simple.
    destruct (SelectPlainWide.literal k o args) eqn:Wide.
    - unfold check. rewrite (SelectPlainWide.rejected borrowed enabled md x n eb pos idx d k o args eq_refl Wide).
      split; discriminate.
    - split; [reflexivity|]. intros _. exact (instruction os pad obj x n eb pos _ V Built Enc Member EntryOK eq_refl Simple). }
  1,4: change (check x = true <-> access x = true); unfold access; rewrite <- Load,<- Pointer,<- Store,<- !Write;
    unfold check,family_with; destruct n; repeat rewrite orb_false_r; reflexivity.
  { change (check x = true <-> SelectForwardSource.residual x = true).
    rewrite <- (SelectForwardSource.reduced _ _ _ n eb pos idx _ V Built Member eq_refl).
    unfold check,family_with. destruct n; repeat rewrite orb_false_r; reflexivity. }
  unfold residual. cbn [x action].
  destruct (SelectInvokeFamily.find acts) as [[[t q] ws]|] eqn:Found.
  { exact (SelectInvokeFamily.reduction borrowed enabled md os x n eb pos idx acts t q ws
      V Built Enc Member eq_refl (SelectInvokeFamily.found _ _ _ _ Found)). }
  destruct acts as [|a tail]; [reflexivity|]. destruct a; try reflexivity.
  - destruct tail as [|a tail]; [reflexivity|]. destruct a; try reflexivity; destruct tail; try reflexivity.
    + destruct a; try reflexivity.
      eapply SelectDispatchFamily.reduction; [exact V|exact Member|reflexivity|right; right; left; reflexivity|].
      exact (entry_frame _ _ _ _ EntryOK).
    + split; [now intros|]. intros _.
      exact (SelectGetterSource.enumerated Built Enc V borrowed enabled x n eb pos idx _ _ Globals Member eq_refl).
    + split; [now intros|]. intros _.
      exact (SelectConsumeSource.sufficient md borrowed enabled i f pl rc n eb pos idx _ _ _ _ V M Low C EntryOK B Op Cursors).
  - destruct tail; [|reflexivity]. split; [now intros|]. intro _H.
    pose proof (SelectCursorItems.snapshot md x V M Low C n eb pos idx _ _ B Op eq_refl) as Snapshot.
    unfold check,family_with. rewrite Snapshot. repeat rewrite orb_true_r. reflexivity.
Qed.

Definition instructions i f pl rc n eb :=
  forall k op, nth_error (eb_insts eb) k = Some op ->
    let x := Item i f pl rc (Instruction n eb k op) in
    SelectFence.fam_fence x = false -> simple_instruction op = false -> residual x.

Definition remaining i f pl rc :=
  setjmp_func f = false /\ SelectConsumeSource.ready f /\ check (Item i f pl rc Entry) = true /\
  forall n eb, nth_error (allocated_blocks pl) n = Some eb ->
    instructions i f pl rc n eb /\ rest rc (eb_jump eb).

Theorem complete os pad obj : valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj -> SelectGetterSource.covered md = true ->
  (forall i f pl rc, nth_error md i = Some (IFunc f) -> lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc -> remaining i f pl rc) ->
  all_in_family (family_with borrowed enabled) md = true.
Proof.
  intros V Built Enc Globals Rest. apply (SelectDischarge.complete _ _ _ _ Built). intros i f pl rc At L C.
  destruct (Rest i f pl rc At L C) as (Plain & Cursors & EntryOK & Blocks). split; [exact Plain|]. split; [exact EntryOK|].
  intros n eb B. destruct (Blocks n eb B) as [Ops Need]. split.
  - intros k op Op x Fence. assert (Member : In x (items md)).
    { apply item_origin. exists i,f,pl,rc. split; [exact At|]. split; [exact Plain|]. split; [exact L|]. split; [exact C|].
      apply SelectObligations.actions. exists (Instruction n eb k op). split; [reflexivity|].
      right. right. exists n,eb. split; [exact B|]. right. left. exists k,op. now split. }
    destruct (simple_instruction op) eqn:Simple.
    + exact (instruction os pad obj x n eb k op V Built Enc Member EntryOK eq_refl Simple).
    + apply (proj2 (reduction os pad obj i f pl rc n eb k op V Built Enc Globals Cursors (nth_error_In _ _ At) L C EntryOK
        (nth_error_In _ _ B) (nth_error_In _ _ Op) Member)). exact (Ops k op Op Fence Simple).
  - intro _Auto. exact (terminator i f pl rc n eb V (nth_error_In _ _ At) L C B (entry_frame _ _ _ _ EntryOK) Need).
Qed.

(** Both ordinary and variadic entries install their arguments at the
    expected width. Once we exclude [setjmp_func], only the return
    protocol and live extended values can still prevent entry. *)
Definition entry_shape f pl := pl_return pl = Registers /\
  (forall n, In (n,Extended) (LocatedAllocation.function_temps f) -> ~ LocatedFrameDemand.keep f pl n).

Lemma arguments code pad obj i f pl rc : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines pad code = inl obj -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  setjmp_func f = false ->
  (check (Item i f pl rc Entry) = true <-> entry_shape f pl).
Proof.
  intros V Built Enc M L C Plain. unfold check.
  rewrite (SelectEntryStructure.entry md code pad obj f pl rc borrowed enabled i Entry V Built Enc M L C (or_introl eq_refl)).
  unfold SelectEntryStructure.remaining,SelectEntryStructure.image,entry_shape.
  destruct (pl_return pl) eqn:Ret; [|intuition discriminate].
  destruct (variadic_func f) eqn:Var.
  - pose proof (SelectVariadicInputs.body _ _ _ _ _ _ _ V Built Enc M L C Ret) as Body.
    fold (SelectEntryStructure.variadic_image f pl rc) in Body.
    rewrite Body,(Amd64Setjmp.no_setjmp_sites _ _ _ L Plain). tauto.
  - rewrite (SelectParameters.ordinary _ _ _ _ _ _ _ V Built Enc M L C Var Ret Plain). tauto.
Qed.

Definition bodies :=
   forall i f pl rc, nth_error md i = Some (IFunc f) -> lower_function (module_symbols md) f = Some pl ->
     allocated_context (module_symbols md) f pl = Some rc ->
     setjmp_func f = false /\ SelectConsumeSource.ready f /\ entry_shape f pl /\
     forall n eb, nth_error (allocated_blocks pl) n = Some eb -> instructions i f pl rc n eb.

(** The source names and the function bodies account for every
    refusal once the encoder accepts the listing. Each global copy
    gives rise to a getter and every getter comes from such a copy.
    No caller needs to inspect a block's final jump. *)
Theorem encoded code pad obj : valid md = Some true -> Gimso.compiles_to_amd64 md code ->
  Encode.encode_lines pad code = inl obj ->
  (all_in_family (family_with borrowed enabled) md = true <-> SelectGetterSource.covered md = true /\ bodies).
Proof.
  intros V Compiled Enc.
  pose proof (fun i f pl rc At => arguments code pad obj i f pl rc V Compiled Enc (nth_error_In md i At)) as EntryRule.
  destruct Compiled as (os & Built & -> & _). split.
  - intro All. pose proof (SelectGetterConverse.covered _ _ _ _ _ _ V Built Enc All) as Globals.
    split; [exact Globals|]. intros i f pl rc At L C.
    pose proof (proj1 (forallb_forall _ _) All _ (nth_error_In _ _ (SelectObligations.slot _ _ _ At))) as Slot.
    cbn [items_of] in Slot. rewrite L,C in Slot. destruct (setjmp_func f) eqn:Plain; [discriminate|].
    pose proof (SelectConsumeSource.necessary md borrowed enabled i f pl rc V (nth_error_In _ _ At) L C Slot) as Cursors.
    split; [reflexivity|]. split; [exact Cursors|]. split.
    + apply (proj1 (EntryRule i f pl rc At L C Plain)). apply (proj1 (forallb_forall _ _) Slot). now left.
    + intros n eb B k op Op x _ _.
      assert (Here : In x (function_items i f pl rc)).
      { apply SelectObligations.actions. exists (Instruction n eb k op). split; [reflexivity|].
        right. right. exists n,eb. split; [exact B|]. right. left. exists k,op. now split. }
      assert (Member : In x (items md)) by (apply item_origin; exists i,f,pl,rc; now repeat split).
      apply (proj1 (reduction os pad obj i f pl rc n eb k op V Built Enc Globals Cursors (nth_error_In _ _ At) L C
        (proj1 (forallb_forall _ _) Slot _ (or_introl eq_refl)) (nth_error_In _ _ B) (nth_error_In _ _ Op) Member)).
      exact (proj1 (forallb_forall _ _) Slot _ Here).
  - intros [Globals Rest]. apply (complete os pad obj V Built Enc Globals). intros i f pl rc At L C.
    destruct (Rest i f pl rc At L C) as (Plain & Cursors & EntryOK & Ops).
    split; [exact Plain|]. split; [exact Cursors|]. split; [now apply (proj2 (EntryRule i f pl rc At L C Plain))|].
    intros n eb B. split; [exact (Ops n eb B)|].
    destruct (eb_jump eb) as [j| |] eqn:J; [|exact I|eapply SelectPairForms.remaining; eassumption].
    pose (x := Item i f pl rc (Terminator n eb)).
    destruct (SelectJumpInput.origin md _ x V (nth_error_In _ _ At) L C eb j (nth_error_In _ _ B) J)
      as (src & Eq & _). change (fn x) with f in Eq. change (lowered x) with pl in Eq.
    rewrite Eq,(proj1 EntryOK). destruct src,(fn_ret f); try exact I.
    cbn [lower_jump]. destruct (existsb _ _); exact I.
Qed.
End File.
