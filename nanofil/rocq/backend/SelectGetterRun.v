(** A pointer to a global can become a root during the instruction
    that copies it. We follow the caller through the [[getter]] and
    save the pointer before the next instruction can use it. *)

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm SelectRoutes
  SelectWindows SelectLoad SelectLet SelectCompare SelectInv LocatedNeed SelectTyped SelectTerms
  SelectGetterForm SelectGetterSetup SelectGetterRoots SelectGetterResult SelectLiveness SelectRuntimePoll SelectPointerFrame SelectRouting.
From Backend Require SelectGetter SelectCold SelectRun.
From Backend Require LocatedCuts SelectRuntime SelectAllocForm SelectMapLocal SelectWeak SelectFunctionGet.
From Backend Require SelectLocalHeapWrite SelectLocalKeep SelectLocalState.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section CallerMode.
Context {allow_locals : bool}.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

Lemma local_label n : force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  SelectWeak.object_value w md ge n -> exists dst, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst /\
    (dst < List.length (output_lines os))%nat.
Proof.
  intros Built Unique [Data|[Test _]].
  - destruct (SelectCold.checked_getter _ _ Data) as (lk & al & payload & tag & flags & Member & Flags & _).
    destruct (In_nth_error _ _ Member) as [idx At].
    destruct (SelectGetter.getter_position _ _ _ _ _ _ _ _ _ Built Unique At Flags) as (dst & Label & Lines & _).
    exists dst. split; [exact Label|]. apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ Lines)). discriminate.
  - destruct (SelectFunctionGet.function_position _ _ _ Built Unique Test) as (dst & Label & Lines & _).
    exists dst. split; [exact Label|]. apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ Lines)). discriminate.
Qed.

(** A local [[getter]] needs no evidence about the file's imports.
    For a call through the procedure linkage table we ask about the
    symbol that this instruction names. *)
Definition external_name x := match action x with
  | Instruction _ _ _ (EPlain _ (PAbi [AOrigin; AGetter (GetExternal n) _])) => Some n
  | _ => None end.

Theorem getter_run_by {result : FileCall.exit_contract} (mode : routing a) : SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> environment_of md rt ge ->
  (forall x, In x (items md) -> exists loc, symbol_address rt (origin_label (cx_name (rc_cx (context x))) "c") = Some loc /\
    0 <= loc < size_modulus S64) ->
  (forall n dst remote u, label_pc (output_lines os) (getter_symbol (name_text n)) = Some dst ->
    (dst < List.length (output_lines os))%nat -> stays mode (ins0 "call" [get_operand remote n]) u) ->
  forall c x, (forall n, external_name x = Some n -> copies_global md n ->
    (imported_ok md n = false -> SelectWeak.weak_links w md ge) /\
    (imported_ok md n = true ->
      (forall base, SelectRuntime.function_lower w n = Some base -> lookup n (ge_globals ge) = Some (mkPtr base (Fn n))) /\
      crossing (policy_of mode) (output_lines os) w md ge c n)) ->
  forall l pc u, fam_get md x = true -> site os md x l pc -> cuts os md pc = true -> reaches mode c pc u ->
    inv_by w md os a ge allow_locals mode c l pc u ->
    run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md)
      (region_post (lc_mem l) (rep os md (inv_by w md os a ge allow_locals mode))) c false l pc u.
Proof.
  intros Honest Valid Built Labels Environment Origins LocalRoute c x Remote l pc u Ok Site Cut Machine Inv.
  destruct (getter_shape _ _ Ok) as (ord & eb & off & idx & n & d & remote & Act & Test & Dest & Source).
  apply andb_true_iff in Dest as [Dest Check]. unfold SelectAllocForm.result_ok in Dest. cbn zeta in Dest.
  destruct (slot _ _) as [dest|] eqn:Slot; [|discriminate]. rewrite !andb_true_iff,negb_true_iff in Dest.
  destruct Dest as [[[Wide Member] Kept] AddrOk]. apply temp_member in Member.
  destruct (getter_window os md x _ _ _ _ _ _ _ remote Valid Built Labels Act Test AddrOk Wide Slot Check) as (Lines & Len & Empty).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PAbi [AOrigin; AGetter (get_kind remote n) d])) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Locals].
  destruct Phase as [inner fr st cs fuel pc u Frame Load Seed Incoming Before|l pc u Control [entry Active] _|l pc u r' z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (copy_source _ _ _ _ _ _ _ _ _ _ _ Aligned Prefix Pick (Source _ B)) as (lead & trail & Code & Lead & Trail).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (ins := lead ++ Let d P Copy [Global n] :: (trail ++ extra) ++ rest).
    assert (Pt : pt = Exec (b_label b) ins (b_jump b)) by (rewrite Point; unfold ins; now rewrite <- app_assoc).
    clear Point. subst pt.
    assert (End : S (S (S (S (S (S (start os x)))))) =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start. unfold emitted in Len. rewrite Act in Len |- *. rewrite flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (Interior : forall j, (start os x < j < start os x + 6)%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. cbn [skipn find]. now rewrite Len. }
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LD : pm_lower pm d = HSlot dest).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home. unfold kept in Kept. now rewrite Kept,Slot. }
    rewrite <- Pm in Check. rewrite <- Inventory in Member.
    assert (Kind : forall k, In (d,k) (pm_temps pm) -> k = P).
    { rewrite Inventory in Member |- *. intros k I. exact (LocatedCuts.unique_class _ _ _ _ Unique I Member). }
    assert (Last : prepared_insts (trail ++ extra) = []) by (unfold prepared_insts in *; now rewrite flat_map_app,Trail,Extra).
    pose proof Program as (_ & Plain & Reads & Env).
    destruct (reached_live _ _ _ _ _ Valid Plain Reads Env Ready Path) as (state & Rel & _ & History).
    destruct Roots as (K & ro & arrays & Heap & Exclude & [Live _] & Wait & Scanned & Free). destruct (Origins x X) as (loc & Symbol & Size).
    rewrite Lines in Placed.
    set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    set (rel := region_post m (rep os md (inv_by w md os a ge allow_locals mode))).
    refine (getter_setup_by a ge mode rel c (start os x) u w md K ro arrays entry curr (lowered x) (context x) loc
      (get_operand remote n) d Ready Plan Ctx Check Active Map Live Wait Heap
      Symbol Size Machine Placed (Interior (S (start os x)) ltac:(lia)) (Interior (S (S (start os x))) ltac:(lia)) _).
    intros Prepared Back Current Parents Before TLS Addr Reach Here.
    destruct (placed_cons _ _ _ _ Here) as [Call TailLines].
    assert (Room : (S (S (S (start os x))) < List.length (output_lines os))%nat).
    { apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ TailLines)). discriminate. }
    assert (Copy : In (Let d P Copy [Global n]) (b_insts b)).
    { rewrite (proj1 (proj2 (proj2 Aligned))). apply in_or_app. left. apply in_flat_map.
      exists g. split; [apply in_or_app; right; now left|rewrite Code; apply in_or_app; right; now left]. }
    assert (Copied : copies_global md n).
    { exists (fn x),b,d. split; [exact At|]. split; [exact (nth_error_In _ _ B)|exact Copy]. }
    assert (LocalValue : remote = false -> SelectWeak.object_value w md ge n).
    { intros IsLocal. rewrite IsLocal in Test. destruct Test as [Data|Function]; [now left|].
      right. split; [now apply SelectFunctionGet.local_definition|].
      pose proof (SelectFunctionGet.local_copy _ _ _ _ _ Function At (nth_error_In _ _ B) Copy) as Local.
      destruct (SelectFunctionGet.function_address _ _ _ _ _ _ _ _ Environment Honest Ready Local
        (history_at _ _ _ _ _ _ _ _ Heap)) as (v & g' & Row & _ & _ & Value & _). now exists v. }
    assert (LocalObj : forall target kind t, SelectWeak.object_value w md ge target ->
      stays mode (ins0 "call" [get_operand kind target]) t).
    { intros target kind t Obj. destruct (local_label _ Built Labels Obj) as (dst & Label & Bound).
      exact (LocalRoute target dst kind t Label Bound). }
    refine (getter_roots_by a c ge mode rel (S (S (start os x))) _ w md K ro arrays n remote _ entry (fn x) st locals cs (b_label b) ins (b_jump b) m fuel (lowered x) (context x)
      Valid Plain Reads Built Labels Environment Honest Ready Outside _ At Plan Ctx Check Prepared Back Before Current Parents
      ltac:(eapply SelectMapLocal.same_words; [| |exact Scanned]; reflexivity) Free TLS Addr Reach Call Room _).
    { destruct remote.
      - destruct (Remote n ltac:(unfold external_name; now rewrite Act) Copied) as [Weak Import].
        unfold plt_ok in Test. destruct (imported_ok md n) eqn:CheckImport.
        + right. split; [reflexivity|]. split; [exact (proj2 (imported_copy _ _ _ Valid Built CheckImport))|exact (proj2 (Import eq_refl))].
        + left. destruct (SelectWeak.weak_spec _ _ _ _ _ Built (Weak eq_refl) Copied Test) as [Obj|(target & dst & Label & Body & _)]; [now apply LocalObj|].
          eapply LocalRoute; [exact Label|]. apply nth_error_Some. rewrite (proj1 (placed_cons _ _ _ _ (proj1 Body))). discriminate.
      - left. apply LocalObj. now apply LocalValue. }
    { destruct remote.
      - destruct (Remote n ltac:(unfold external_name; now rewrite Act) Copied) as [Weak Import].
        unfold plt_ok in Test. destruct (imported_ok md n) eqn:CheckImport.
        2: { right. destruct (SelectWeak.weak_spec _ _ _ _ _ Built (Weak eq_refl) Copied Test) as [Obj|(target & dst & Label & Body & Same & Obj)]; [now left|].
          right. exists target,dst. split; [exact Label|]. split; [exact Body|]. split; [exact Same|]. split; [exact Obj|]. intros t. now apply LocalObj. }
        destruct (imported_copy _ _ _ Valid Built CheckImport) as [Value External]. left. split; [reflexivity|].
        exact (conj (Value Copied) (conj (proj1 (Import eq_refl)) External)).
      - right. left. now apply LocalValue. }
    clear Copy. intros t base cap more ro' arr after Lookup AX DX Mapped Frame Retained Live' Wait' Slots Lock Root OldStack Trace KeepWords. rewrite Interior by lia.
    destruct (here _ _ _ _ _ _ _ _ Frame) as (pl & rc & Plan' & Ctx' & Body).
    cbn [after SelectCopy.at_inst lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
    rewrite Ctx in Ctx'. injection Ctx' as <-.
    assert (Good : slot_ok (context x) entry t dest).
    { eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P dest Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
      rewrite <- Pm; [exact Member|now right]. }
    assert (Home : output_home pm (context x) entry t d /\ pm_home pm d <> HSlot dest).
    { apply (SelectAllocForm.address_home _ x _ _ _ _ _ Ctx Pm Kept AddrOk). intros e Place.
      eapply (slots _ _ _ _ _ _ _ _ Frame _ _ d P e Plan Ctx); cbn [after SelectCopy.at_inst lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
    destruct Home as [Out Sep].
    refine (helper_moves_by md a mode ge (cuts os md) rel c entry (fn x) (lowered x) (context x) st locals cs (b_label b) curr (trail ++ extra) rest (b_jump b)
      m fuel t d Copy [Global n] dest (S (S (S (start os x)))) base base _ Plan Ctx Out Wide Slot Member Kind Sep LD
      (bounds_at _ _ _ _ _ _ _ _ Frame) Good Body (local_locations _ _ _ _ _ _ _ _ lead _ _ _ _ Lead) Last ltac:(discriminate) _ AX DX TailLines _ _ _); [|apply Interior; lia|apply Interior; lia|].
    { intros fr _. cbn [inst_step op_arg_classes map2_option value_x]. now rewrite Lookup. }
    intros out v next Local State M Private Update Words.
    destruct (carry_path w md ge c _ _ _ Valid Plain Reads Env Ready Path Local) as (Reach' & _ & Earlier).
    assert (Prior : forall y e, In (y,P) (function_temps (fn x)) -> needed (fn x) (Exec (b_label b) rest (b_jump b)) y ->
      pm_lower pm y = HSlot e -> e <> dest -> needed (fn x) (Exec (b_label b) ins (b_jump b)) y /\ exists p, read_temp pm st y P = Some (WPtr p)).
    { intros y e Class Need SlotY Ne. assert (Other : ~ In y [d]) by (intros [->|[]]; congruence).
      pose proof (proj1 (Earlier y Need Class Other e SlotY)) as LiveY.
      split; [exact LiveY|exact (needed_pointer _ _ _ _ _ _ _ Valid Plain Env Ready Rel History Class LiveY)]. }
    destruct (pair_frame w md os a c entry (fn x) st (after_poll st t) out locals cs (b_label b) ins rest (b_jump b) m fuel
      t v more more ro' arr dest base _ _ _ Valid At (SelectRuntime.linked_origins _ _ Honest) Slots Ready Frame Plan Ctx Live' Wait' Lock State M Private (fun _ H => H) (fun _ _ H => H) (fun _ _ _ _ H => H)
      Retained Root Update (or_intror (conj (SelectAuxCut.prior_headers _ _ _ _ _ _ _ _ _ _ _ _ Active Locals
        ltac:(discriminate) Plan Ctx ltac:(intros e Safe _ _; apply KeepWords; destruct Safe; constructor; assumption)) Words)) Prior) as [Frame' Resident].
    rewrite End,Cut'. apply as_tree,SelectRun.leaf. split; [reflexivity|]. split; [now apply Site'|]. constructor; try assumption.
    + exact (replay_local _ _ _ _ _ _ _ Program Ready Replay Local).
    + unfold backed. rewrite M. exact Mapped.
    + apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
    + destruct Resident as (Heap' & Active' & Parents'). exists more,ro',arr. split; [exact Heap'|].
      split.
      { split.
        - refine (SelectLocalHeapWrite.exclude_stack _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Locals Plan Ctx (proj1 Exclude) _).
          intros h obj Found _ KindOf New. exact (OldStack h obj New Found KindOf).
        - eapply SelectAuxCut.result_homes with (K:=more) (ro:=ro');
            [exact Active|exact (here _ _ _ _ _ _ _ _ Frame')|exact Plan|exact Ctx| |reflexivity|reflexivity|reflexivity|
             |exact Words|].
          + eapply SelectAuxCut.registers; [| | |apply Trace; [exact Locals|split; [exact (proj1 Exclude)|]]]; try reflexivity.
            eapply SelectAuxCut.registers; [| | |exact (proj2 Exclude)]; reflexivity.
          + intros e Safe _ _. apply KeepWords. destruct Safe. constructor; assumption.
          + intros lw k Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|].
            intros q Q. destruct (metadata_at _ _ _ _ _ _ _ _ Heap q Q), (metadata_at _ _ _ _ _ _ _ _ Heap' q Q). split; congruence. }
      split; [|exact Parents'].
      apply at_cut; [|exact Active']. destruct (reached_ready _ _ _ _ _ Valid Plain Reads Env Ready Path) as [_ [D R]].
      exact (SelectForwardKeep.past_helper (fn x) D (b_label b) lead (Let d P Copy [Global n]) (trail ++ extra) rest (b_jump b) R ltac:(discriminate) Last).
    + eapply SelectLocalState.carry; [exact Locals|reflexivity|reflexivity|reflexivity|discriminate|discriminate| |auto|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Active))|exact (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ Frame'))|].
      * symmetry. unfold ins. cbn [SelectLocalState.remaining next cursor lc_frame lf_at].
        rewrite (skip_declarations _ _ Lead). exact (skip_declarations _ _ Last).
      * intros pl rc f Lower Context y k Layout. unfold f in Lower,Context,Layout. cbn [lc_frame lf_fn] in Lower,Context,Layout.
        rewrite Plan in Lower. injection Lower as <-. rewrite Ctx in Context. injection Context as <-.
        eapply SelectLocalKeep.kept_binding; [exact Layout|exact (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)|].
        intros e Safe Away _. rewrite (Words e (slot_align _ _ _ _ Safe) ltac:(cbn [lf_fn] in Away; rewrite <- Pm in Away; exact Away)).
        apply KeepWords. destruct Safe. constructor; assumption.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

(** A single file has no foreign calls. Its schedule still selects
    the flags used by each local instruction. *)
Theorem getter_run (hs : nat -> nat -> havoc) {result : FileCall.exit_contract} :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> environment_of md rt ge -> SelectWeak.weak_links w md ge ->
  (forall n, value_only_import md n \/ SelectRuntime.outside_name md n -> copies_global md n -> forall base,
    SelectRuntime.function_lower w n = Some base -> lookup n (ge_globals ge) = Some (mkPtr base (Fn n))) ->
  (forall x, In x (items md) -> exists loc, symbol_address rt (origin_label (cx_name (rc_cx (context x))) "c") = Some loc /\
    0 <= loc < size_modulus S64) -> preserving w md os a ge allow_locals hs (result:=result) (fam_get md).
Proof.
  intros H V B U E W I O x c l pc u.
  refine (getter_run_by (FileRun a hs) H V B U E O _ c x _ l pc u).
  - intros. reflexivity.
  - intros n _ Copy. split; [intros; exact W|]. intros Test. split.
    + exact (I n (proj1 (imported_copy _ _ _ V B Test) Copy) Copy).
    + intros p v state K ro arr s line _ _ Impossible. discriminate.
Qed.
End File.
End CallerMode.
