(** Taking a snapshot reads a hidden pointer parameter. Consuming an
    argument reads an ordinary pointer and calls the runtime. We recover
    both pointers from the allocation, including their [[lower]] words. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Asm Plan Fuse Abi Layout Emit EmitInst Regs
  Amd64Survives Amd64StaticUsesLines Amd64EmitAllocation Amd64Lowering Amd64Compiled
  Amd64Frame Located LocatedAllocation SelectLayout SelectWindows SelectDriver
  SelectLoadForm SelectLet SelectSpill SelectAllocForm SelectExternal SelectCursorForm
  SelectOperands SelectFamilies.
From Backend Require LocatedBindings LocatedSlots LocatedCuts LocatedFrameDemand
  Amd64AllocatedChoice Amd64AllocatedClasses Amd64AllocatedDestination Amd64AllocatedDefs
  SelectFusedChecks SelectJumpRead SelectPollLayout SelectOrigin SelectParityItems SelectInvoke
  SelectEntryStructure SelectBodyEntry Amd64Word.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition consume idx k v size d := EPlain idx (PAbi [AOrigin; AConsumeVa k v size d]).

Lemma original sy f pl eb idx acts d k op v : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PAbi acts)) (eb_insts eb) ->
  cursor_op acts = Some (Let d k op [v]) ->
  exists b, In b (fn_blocks f) /\ In (Let d k op [v]) (b_insts b).
Proof.
  intros Low B I Op. destruct (SelectOrigin.block_source _ _ _ _ Low B) as (b & gs & Member & _ & _ & Src & Code & _ & _ & Groups).
  rewrite Code in I. pose proof (intervals_cover gs Groups) as Cover.
  assert (Here : In (Let d k op [v]) (prepared_insts (flat_map source gs))).
  { clear -Cover I Op. induction Cover as [|xs y rest ys Chunk More IH]; [contradiction|].
    apply in_app_iff. destruct I as [->|H].
    - left. rewrite (selected _ _ _ _ Op Chunk). now left.
    - right. exact (IH H). }
  apply in_flat_map in Here as (raw & InRaw & Prepared).
  exists b. split; [exact Member|]. rewrite Src. apply in_or_app. left.
  assert (Eq : prepared_check raw = Let d k op [v]) by (destruct raw; try contradiction; destruct Prepared as [E|[]]; exact E).
  unfold cursor_op in Op. repeat match type of Op with (match ?u with _ => _ end) = _ => destruct u end;
    try discriminate; injection Op as <- <- <- <-; unfold prepared_check in Eq;
    repeat match type of Eq with (match ?u with _ => _ end) = _ => destruct u end;
    discriminate || now rewrite <- Eq.
Qed.

Section File.
Context (md : Syntax.module) (x : plan_item).
Let f := fn x.
Let pl := lowered x.
Let rc := context x.
Let sy := module_symbols md.
Hypothesis V : valid md = Some true.
Hypothesis M : In (IFunc f) md.
Hypothesis Low : lower_function sy f = Some pl.
Hypothesis C : allocated_context sy f pl = Some rc.

Lemma saved n k : In (n,k) (function_temps f) -> proof_class k = false ->
  In n (materialized f (allocated_blocks pl)) -> kept x n = true /\ temp x n k = true.
Proof.
  intros Def Data Live. split.
  - unfold kept,has_home. fold f pl. apply andb_true_iff. split.
    + apply existsb_exists. exists n. split; [exact Live|now apply name_eqb_true].
    + destruct (lookup _ _) as [h|] eqn:E; [|reflexivity].
      destruct (lookup_some_in _ _ _ _ E) as (a & Eq & I). apply name_eqb_true in Eq. subst a.
      rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) I Def).
      destruct k; discriminate || reflexivity.
  - apply existsb_exists. exists (n,k). split; [exact Def|]. cbn [fst snd].
    rewrite (proj2 (name_eqb_true _ _) eq_refl). destruct k; reflexivity.
Qed.

Lemma pointer n : In (n,P) (function_temps f) -> In n (materialized f (allocated_blocks pl)) ->
  cursor_home x n = true.
Proof.
  intros Def Live. destruct (saved _ _ Def eq_refl Live) as [K T].
  unfold cursor_home. rewrite K,T. fold rc.
  pose proof (LocatedSlots.slot_context _ _ _ _ C) as Selected.
  pose proof (Amd64AllocatedChoice.selected_homes _ _ _ _ Low Selected) as Homes.
  pose proof (Amd64AllocatedClasses.numbered_definition f n P Def) as Number.
  unfold Amd64AllocatedChoice.accepted_homes in Homes. unfold context_selection in Selected.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  destruct Number as (i & h & _ & At & Kind & Member).
  rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V M) Member Def) in Kind.
  destruct Homes as (rm & _ & Words). destruct Selected as (regs & _ & Choice).
  pose proof (Amd64AllocatedChoice.value_home _ _ _ _ _ _ Words (ex_intro _ P (conj Kind eq_refl)) At) as Home.
  destruct (Amd64AllocatedDestination.allocated_root _ (rev' ns) cm regs _
    (LocatedSlots.body_root _ _ _ _ _ V M Low Def)) as [off Root].
  assert (Slot : slot (rc_cx rc) (KLower (KTmp n)) = Some off) by (rewrite Choice; exact Root).
  rewrite Slot. unfold locate. unfold Amd64AllocatedState.numbered_home in Home. cbn [key_pm_loc] in Home.
  destruct (nm_find n (rc_reg rc)); [reflexivity|]. destruct (slot _ _); discriminate || reflexivity.
Qed.

Lemma result d : In (d,P) (temp_defs f) -> In d (materialized f (allocated_blocks pl)) -> result_ok x d = true.
Proof.
  intros Def Live. destruct (saved _ _ (LocatedBindings.inventory_in _ _ Def) eq_refl Live) as [K T].
  destruct (Amd64AllocatedDestination.selected_pointer_root _ _ _ _ _ _ V M Low
    (LocatedSlots.slot_context _ _ _ _ C) Def) as (Kind & dest & Root & Apart).
  pose proof (proj2 (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def eq_refl)) as Place.
  unfold result_ok,temp_is_w,address_ok. cbn zeta. fold rc. rewrite Root,Kind,K,T.
  unfold has_location in Place. destruct (nm_find d (rc_reg rc)); [reflexivity|].
  destruct (slot (rc_cx rc) (KTmp d)) as [off|] eqn:E; [|discriminate].
  cbn [negb andb]. apply negb_true_iff,Z.eqb_neq. intro Eq. subst off. exact (Apart d E).
Qed.

Local Definition safe := uninterrupted runtime_name.
Lemma load n : forallb safe (rflight_load rc (Tmp n)) = true.
Proof.
  unfold rflight_load. rewrite forallb_app. apply andb_true_iff. split; [apply SelectFusedChecks.load|].
  unfold rlower_load,lower_load,slot_load,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma write d : forallb safe (rstore_key rc "rax" (KTmp d)) = true.
Proof.
  unfold rstore_key. destruct (nm_find _ _); [reflexivity|]. unfold slot_store,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma store d : forallb safe (rflight_store rc d) = true.
Proof.
  unfold rflight_store. rewrite forallb_app,write. unfold slot_store,with_slot. destruct (slot _ _); reflexivity.
Qed.

Lemma destination b d k op v : In b (fn_blocks f) -> In (Let d k op [v]) (b_insts b) -> In (d,k) (temp_defs f).
Proof.
  intros B I. apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
  apply in_flat_map. exists (Let d k op [v]). split; [exact I|now left].
Qed.

(** The source instruction makes the function variadic. Its hidden
    parameter therefore has a home even if no ordinary operand names it. *)
Theorem snapshot n eb pos idx off d : In eb (allocated_blocks pl) ->
  In (EPlain idx (PAbi [ASnapshotCursor off d])) (eb_insts eb) ->
  action x = Instruction n eb pos (EPlain idx (PAbi [ASnapshotCursor off d])) -> fam_snapshot x = true.
Proof.
  intros B I Act. destruct (original _ _ _ _ _ _ d P VaArgs (Const off) Low B I eq_refl) as (b & Here & Src).
  assert (Var : variadic_func f = true).
  { unfold variadic_func. apply orb_true_iff. right. apply existsb_exists. exists b. split; [exact Here|].
    apply existsb_exists. exists (Let d P VaArgs [Const off]). now split. }
  assert (Param : In (P,va_snapshot) (body_params f)) by (unfold body_params; rewrite Var; apply in_or_app; right; now left).
  unfold fam_snapshot,emitted. rewrite Act. apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply pointer; apply in_or_app; left; apply in_map_iff; now exists (P,va_snapshot).
    + apply (result _ (destination _ _ _ _ _ Here Src)). apply in_or_app. right. apply in_flat_map.
      exists eb. split; [exact B|]. apply in_or_app. right. apply in_flat_map. eexists. split; [exact I|now left].
  - change (forallb safe (reinst_lines rc (eb_label eb) (EPlain idx (PAbi [ASnapshotCursor off d]))) = true).
    cbn [reinst_lines rpinst_lines flat_map raction_lines]. rewrite !forallb_app,load,store.
    assert (Literal : forallb safe (rload rc (Const off) L "d") = true) by apply SelectFusedChecks.load.
    now rewrite Literal.
Qed.

(** The ABI chooses the width from the result class. The same lowering
    step records the cursor read, which prevents a fusion from discarding
    its definition. *)
Lemma consumed eb idx k q size d : In eb (allocated_blocks pl) ->
  In (consume idx k (Tmp q) size d) (eb_insts eb) -> In (q,P) (function_temps f) ->
  size = (match k with W | Single => 4 | Extended => 16 | _ => 8 end) /\
  In q (materialized f (allocated_blocks pl)).
Proof.
  intros B I Def. unfold consume in I.
  assert (Origin : exists fs payload, fused_blocks (fn_params f) (fn_blocks f) = Some fs /\
    all_some (lower_block sy payload (fn_ret f) (pl_return pl) (auxiliary_reads fs)) fs = Some (pl_blocks pl)).
  { pose proof Low as Plan. unfold lower_function in Plan. repeat match type of Plan with
    | (match ?v with _ => _ end) = _ => destruct v eqn:?
    end; try discriminate. injection Plan as Eq. rewrite <- Eq. cbn [pl_blocks pl_return]. eauto. }
  destruct Origin as (fs & payload & Fuse & All).
  assert (Source : size = (match k with W | Single => 4 | Extended => 16 | _ => 8 end) /\ In q (flat_map fused_reads fs)).
  { rewrite allocated_blocks_map in B. apply in_map_iff in B as (pb & <- & Block).
    pose proof (proj1 (block_bound q _ pb nm_empty) idx _ I) as Op.
    destruct (all_some_out _ _ _ _ All Block) as (fb & Member & Lower).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. destruct (all_some_out _ _ _ _ Run Op) as (fi & Here & Step).
    assert (Fi : size = (match k with W | Single => 4 | Extended => 16 | _ => 8 end) /\ fi = FPlain (Let d k VaArg [Tmp q])).
    { unfold lower_inst in Step. repeat match type of Step with
      | (match ?v with _ => _ end) = _ => destruct v
      end; try discriminate.
      all: try match type of Step with context [small_copy ?s ?n ?r ?args] =>
        destruct (small_copy s n r args) as [filter|]; [destruct filter|]; discriminate end.
      all: inversion Step; subst; now split. }
    destruct Fi as [Size ->]. split; [exact Size|]. apply in_flat_map. exists fb. split; [exact Member|].
    unfold fused_reads. apply in_or_app. right. apply in_or_app. right. apply in_flat_map.
    exists (FPlain (Let d k VaArg [Tmp q])). split; [exact Here|now left]. }
  destruct Source as [Size Read]. split; [exact Size|].
  assert (Value : In (q,P) (Amd64AllocatedDefs.values_of (Amd64AllocatedDefs.original_temps (body_params f) (fn_blocks f))))
    by (apply filter_In; now split).
  rewrite (Amd64AllocatedDefs.fused_results_preserved _ _ _ _ Fuse) in Value.
  apply filter_In in Value as [Value _]. apply in_app_iff in Value as [Param|Body]; apply in_or_app.
  - left. apply in_map_iff in Param as ([a v] & Eq & H). injection Eq as -> ->. apply in_map_iff. now exists (P,q).
  - right. apply in_flat_map in Body as (fb & Here & D).
    destruct (all_some_in _ _ _ _ All Here) as (pb & Lower & Member).
    unfold lower_block in Lower. destruct (all_some _ _) as [pis|] eqn:Run in Lower; [|discriminate].
    injection Lower as <-. apply in_app_iff in D as [Phi|Result].
    + apply in_flat_map. rewrite allocated_blocks_map. apply in_map with (f:=build_eblock (plan_read_counts_acc (pl_blocks pl) nm_empty)) in Member.
      eexists. split; [exact Member|]. apply in_or_app. left. rewrite (proj2 (selected_header _ _)).
      apply in_map_iff in Phi as ([r a ps] & Eq & H). injection Eq as -> ->. apply in_map_iff. now exists (Syntax.Phi q P ps).
    + apply in_flat_map in Result as (fi & F & R). destruct (all_some_in _ _ _ _ Run F) as (p & L & H).
      assert (Survives : In q (flat_map after_defs (allocated_blocks pl))).
      { apply (retained_definition q _ _ _ _ B I (or_introl eq_refl)).
        apply in_flat_map. eexists. split; [exact Member|]. apply in_flat_map. exists p. split; [exact H|].
        eapply SelectJumpRead.result; [exact Here|exact F|exact L|exact Read|]. apply in_map_iff. now exists (q,P). }
      apply in_flat_map in Survives as (e & E & D). apply in_flat_map. exists e. split; [exact E|]. apply in_or_app. now right.
Qed.

Lemma linked eb idx k q size d : In eb (allocated_blocks pl) ->
  In (consume idx k (Tmp q) size d) (eb_insts eb) -> rc_framed rc = true.
Proof.
  intros B I. enough (Reach : forall ctx, lines_reach_safepoint (reblocks_lines_acc ctx (allocated_blocks pl) []) = true).
  { pose proof C as Alloc. unfold allocated_context in Alloc. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
    destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate]. injection Alloc as Eq. rewrite <- Eq. apply Reach. }
  intro ctx. destruct (emitted_instruction ctx _ [] _ _ B I) as (pre & post & ->).
  unfold lines_reach_safepoint. rewrite !existsb_app. apply orb_true_iff. right. apply orb_true_iff. left.
  apply existsb_exists. exists (ins0 "call" [plt "filc_get_next_ptr_bytes_for_va_arg"]). split; [|reflexivity].
  cbn [consume reinst_lines rpinst_lines flat_map raction_lines app]. repeat rewrite in_app_iff. cbn [In]. tauto.
Qed.

(** The entry check excludes a materialized extended result. For a
    temporary cursor the caller also needs a supported result class
    and a frame without local objects. *)
Theorem remaining n eb pos idx k v size d : In eb (allocated_blocks pl) ->
  In (consume idx k v size d) (eb_insts eb) ->
  action x = Instruction n eb pos (consume idx k v size d) ->
  frame_encodable (rc_cx rc) ->
  (forall t, In (t,Extended) (function_temps f) -> ~ LocatedFrameDemand.keep f pl t) ->
  (temp_consume x = true <->
    (exists q, v = Tmp q) /\ k <> Single /\ SelectInvoke.no_local_objects f = true).
Proof.
  intros B I Act Fits Narrow. split.
  - unfold temp_consume. rewrite Act. destruct v as [q| |]; cbn [consume]; try discriminate.
    rewrite !andb_true_iff. intros [[[Source _] Dest] _]. split; [now exists q|]. split.
    + intro Eq. subst k. discriminate.
    + apply andb_true_iff in Source. exact (proj1 Source).
  - intros [(q & ->) [NotSingle Empty]].
    destruct (original _ _ _ _ _ _ d k VaArg (Tmp q) Low B I eq_refl) as (b & Here & Src).
    destruct (LocatedBindings.let_checks md f d k VaArg [Tmp q] [P]
      (validated_inst _ _ _ _ V M Here Src) eq_refl) as [Ok [[_ [Bad _]]|Use]]; [discriminate|].
    cbn [combine forallb fst snd] in Use. rewrite andb_true_r in Use.
    assert (Input : In (q,P) (function_temps f)).
    { unfold valid_use in Use. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
      destruct (lookup_some_in _ _ _ _ E) as (a & Eq & D). apply name_eqb_true in Eq. subst a.
      apply LocatedBindings.inventory_in. destruct h; discriminate || exact D. }
    destruct (consumed _ _ _ _ _ _ B I Input) as [Width Live].
    pose proof (pointer _ Input Live) as Cursor.
    assert (Check : SelectPollFrame.check (allocated_placement f pl rc) rc = true).
    { apply (SelectPollLayout.structural _ _ _ _ _ V M Low C). split; [exact (linked _ _ _ _ _ _ B I)|].
      pose proof (Amd64EmitFrame.base_bounds _ _ (SelectPollLayout.ready _ _ _ _ _ V M Low C)).
      unfold frame_encodable in Fits. lia. }
    pose proof (destination _ _ _ _ _ Here Src) as Def.
    assert (Out : In d (materialized f (allocated_blocks pl))).
    { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact B|]. apply in_or_app. right.
      apply in_flat_map. eexists. split; [exact I|now left]. }
    change (negb (proof_class k) = true) in Ok. apply negb_true_iff in Ok.
    pose proof (LocatedBindings.inventory_in _ _ Def) as Inv.
    destruct (saved _ _ Inv Ok Out) as [Keep Temp].
    assert (Class : k = W \/ k = L \/ k = P \/ k = Double).
    { destruct k; try discriminate; try tauto. exfalso. exact (Narrow d Inv Keep). }
    destruct (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def Ok) as [Kind Place].
    unfold temp_consume,source_ok,emitted. rewrite Act. cbn [consume]. fold f pl rc.
    rewrite Empty,Cursor,Check. apply andb_true_iff. split.
    + rewrite Width. destruct Class as [->|[->|[->| ->]]];
        [| |now rewrite (result _ Def Out)|]; unfold temp_is_w; now rewrite Temp,Keep,Kind,Place.
    + change (forallb safe (reinst_lines rc (eb_label eb) (consume idx k (Tmp q) size d)) = true).
      cbn [consume reinst_lines rpinst_lines flat_map raction_lines app]. rewrite !forallb_app,load.
      destruct Class as [->|[->|[->| ->]]]; cbn [rva_arg_load app forallb]; now rewrite ?write,?store.
Qed.
End File.

(** Both entry paths check the frame displacement and the classes of
    the occupied homes. The caller need not repeat either check. *)
Theorem family md borrowed enabled i f pl rc n eb pos idx k v size d :
  valid md = Some true -> In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc ->
  family_with borrowed enabled md (Item i f pl rc Entry) = true ->
  In eb (allocated_blocks pl) -> In (consume idx k v size d) (eb_insts eb) ->
  (family_with borrowed enabled md (Item i f pl rc (Instruction n eb pos (consume idx k v size d))) = true <->
    ((exists q, v = Tmp q) /\ k <> Single /\ SelectInvoke.no_local_objects f = true) \/
    ((exists z, v = Const z) /\ literal_size k size = true)).
Proof.
  intros V M Low C EntryOK B I.
  assert (Facts : frame_encodable (rc_cx rc) /\ SelectHomes.free_homes rc (allocated_placement f pl rc) = true).
  { destruct (entry_forms md borrowed enabled i f pl rc Entry EntryOK (or_introl eq_refl)) as [Fixed|Body].
    - destruct (entry_spec _ _ _ Fixed) as (b & bs & im & _ & _ & _ & _ & _ & _ & _ & Fit & _ & Free & _).
      split; [|exact Free]. apply Amd64Word.fits_signed_iff in Fit. exact (Z.lt_le_incl _ _ (proj2 Fit)).
    - destruct (SelectBodyEntry.body_spec _ _ _ Body) as (b & bs & im & rs & _ & _ & _ & _ & _ & _ & _ & _ & Fit & _ & Free & _).
      split; [|exact Free]. apply Amd64Word.fits_signed_iff in Fit. exact (Z.lt_le_incl _ _ (proj2 Fit)). }
  destruct Facts as [Fits Free]. pose proof (proj1 (SelectEntryStructure.homes _ _ _ _ _ V M Low C Fits) Free) as Narrow.
  pose (x := Item i f pl rc (Instruction n eb pos (consume idx k v size d))).
  change (family_with borrowed enabled md x = true <->
    ((exists q, v = Tmp q) /\ k <> Single /\ SelectInvoke.no_local_objects (fn x) = true) \/
    ((exists z, v = Const z) /\ literal_size k size = true)).
  rewrite <- (remaining md x V M Low C n eb pos idx k v size d B I eq_refl Fits Narrow).
  assert (Literal : literal_consume x = true <-> (exists z, v = Const z) /\ literal_size k size = true).
  { destruct v as [q|z|g]; cbn [literal_consume x action consume]; split; try discriminate.
    - intros [[a Bad] _]. discriminate.
    - intro Size. split; [now exists z|exact Size].
    - now intros [_ Size].
    - intros [[a Bad] _]. discriminate. }
  rewrite <- Literal,<- orb_true_iff. destruct n;
    change ((fam_consume x || false || false) = true <-> fam_consume x = true); now rewrite !orb_false_r.
Qed.
