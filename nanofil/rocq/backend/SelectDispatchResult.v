(** A call through a pointer defines its result even if the caller
    never reads it. When a pointer spills, the frame allocator keeps
    its two words in different slots. *)
From Stdlib Require Import List Bool ZArith.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Compiled Located LocatedAllocation SelectDriver SelectFamilies
  SelectImportLane SelectInvoke SelectHomes SelectWindows.
From Backend Require SelectInvokeArguments SelectInvokeDestination SelectInvokeEntry
  SelectJumpInput SelectParityItems LocatedAbi LocatedBindings SelectResult SelectCall
  SelectLanes SelectForwardTrace LocatedSlots SelectDispatchOperands SelectDynamicForm
  SelectFastForm SelectDispatchItems SelectPacket Amd64Xmm.
Import ListNotations.

Local Lemma lane x p n : word_input x (lane_class p) (Tmp n) = true ->
  temp_is_w (context x) n = false -> import_destination x (Lane p n) = true.
Proof.
  intros Word Width. cbn [import_destination]. change (SelectLanes.floating p) with (lane_class p). rewrite Width.
  unfold word_input,register_input,spilled in Word. unfold spilled.
  destruct (pm_home (placement_of x) n) as [r|off|] eqn:H; [| |discriminate].
  - cbn [andb] in Word. rewrite orb_false_r in Word. now rewrite (reg_at _ _ _ H),SelectForwardTrace.same_home_refl,Word.
  - cbn [orb andb] in Word. now rewrite (proj1 (spill_at _ _ _ H)),Word.
Qed.

Lemma destination md x j eb off idx acts b a p d args q c :
  valid md = Some true -> In (IFunc (fn x)) md -> In x (items md) ->
  action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  allocated_context (module_symbols md) (fn x) (lowered x) = Some (context x) ->
  In b (fn_blocks (fn x)) -> In (RawCall d (Tmp a) args) (b_insts b) ->
  lower_inst (module_symbols md) [] nm_empty (FCall d p args) = Some (PAbi acts) ->
  Abi.fast_result d = Some (q,c) ->
  match d with CTuple _ => True | _ =>
    let out := SelectInvokeEntry.channel d in
    binding_of (context x) out = d /\ import_destination x out = true end.
Proof.
  intros V M X A C B Raw L R. destruct d as [|n k|rs]; [now split| |exact I].
  destruct (SelectInvokeArguments.site _ _ _ _ _ _ X A) as (Low & EB & Op).
  assert (Data : proof_class k = false) by (destruct k; discriminate || reflexivity).
  assert (Def : In (n,k) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact Raw|now left]. }
  assert (Live : In n (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact EB|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact Op|]. change (In n (pinst_defs (PAbi acts))).
    rewrite <- (proj1 (LocatedAbi.dispatch_preserves _ _ _ _ _ _ _ L)). now left. }
  destruct (SelectJumpInput.home _ _ x V M Low C _ _ Def Data Live) as [Word Root].
  assert (Width : temp_is_w (context x) n = class_eqb k W).
  { unfold temp_is_w. rewrite (proj1 (SelectParityItems.home _ _ _ _ _ _ _ V M Low C Def Data)). now destruct k. }
  destruct k; try discriminate; split; try reflexivity;
    try (cbn [SelectInvokeEntry.channel binding_of SelectResult.result_binding SelectCall.destination_result]; now rewrite Width);
    try (apply SelectInvokeDestination.integer; now rewrite Width); try (apply lane; assumption).
  specialize (Root eq_refl). unfold word_input,register_input,spilled in Word.
  change (call_destination x (SelectResult.Pair n) = true). unfold call_destination,destination_ok. rewrite Width,Root.
  destruct (pm_home (placement_of x) n) as [r|slot|] eqn:H; [| |discriminate].
  - cbn [andb] in Word. rewrite orb_false_r in Word. now rewrite (reg_at _ _ _ H),SelectForwardTrace.same_home_refl,Word.
  - cbn [orb andb] in Word. rewrite (proj1 (spill_at _ _ _ H)),Word.
    unfold root_slot in Root. destruct (pm_lower (placement_of x) n) as [|lo|] eqn:Lower; try discriminate.
    assert (Ne : slot <> lo).
    { intros ->. exact (LocatedSlots.root_excludes_payload _ _ _ _ _ _ _ V M Low (LocatedSlots.slot_context _ _ _ _ C)
        (LocatedBindings.inventory_in _ _ Def) (eq_sym Lower) (eq_sym H)). }
    now rewrite (proj2 (Z.eqb_neq _ _) Ne).
Qed.

(** A tuple can look like a scalar after lowering. The source
    comparison rules it out even if the packet decoder succeeds. *)
Definition accepted (dynamic : bool) d := match d with
  | CVoid | CResult _ (W | L | P) => True
  | CResult _ Double => dynamic = true
  | _ => False end.

Definition decoded (dynamic : bool) op idx out p sig args size cells need results :=
  if dynamic then SelectDynamicForm.decode op = Some (idx,out,p,sig,args,size,cells,need,results)
  else exists dst, out = General dst /\ SelectFastForm.decode op = Some (idx,dst,p,sig,args,size,cells,need,results).

Theorem reduction md x j eb off idx acts p sig q ws c size cells need results :
  valid md = Some true -> In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (ADispatch (Tmp p) sig q ws c size cells need results) acts ->
  exists b a gap d args rest, nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Let a F CheckFunction [Tmp p] :: gap ++ RawCall d (Tmp a) args :: rest /\
    SelectPacket.unpack ws = Some args /\ call_signature d args = Some sig /\
    forall dynamic, (Z.eqb sig never_signature = false /\ gap = [] /\ real_head rest /\ accepted dynamic d <->
      exists out, decoded dynamic (EPlain idx (PAbi acts)) idx out p sig args size cells need results /\
        import_destination x out = true /\
        SelectFastForm.source_ok (SelectDirect.call_suffix b eb off) (placement_of x) (binding_of (context x) out) p args = true).
Proof.
  intros V X Act Inv.
  destruct (SelectDispatchItems.source_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V X Act Inv)
    as (M & C & _ & _ & _ & b & a & d & args & gap & rest & B & Src & Gap & Check & Raw & _ & _ & S & R & _ & U & _ & _ & _ & Acts & Plan).
  exists b,a,gap,d,args,rest. split; [exact B|]. split; [exact Src|]. split; [exact U|]. split; [exact S|].
  apply nth_error_In in B. intro dynamic. rewrite Src.
  pose proof (fun r => SelectDispatchOperands.source md x b a p gap d args rest r V M B Check Gap) as Source.
  split.
  - intros (N & G & Head & Kind). exists (SelectInvokeEntry.channel d).
    pose proof (destination _ _ _ _ _ _ _ _ _ _ _ _ _ _ V M X Act C B Raw (Plan [] nm_empty) R) as Dst.
    assert (Scalar : binding_of (context x) (SelectInvokeEntry.channel d) = d /\ import_destination x (SelectInvokeEntry.channel d) = true)
      by (destruct d; contradiction || exact Dst).
    destruct Scalar as [Bind Dest]. split.
    + rewrite Acts. destruct d as [|n k|rs]; [|destruct k|]; destruct dynamic; try contradiction; try discriminate;
        injection R as <- <-; cbn [decoded SelectDispatchItems.actions SelectDynamicForm.decode SelectFastForm.decode SelectInvokeEntry.channel];
        rewrite N; unfold name_eqb; rewrite ?term_eqb_refl,U; cbn [option_map]; eauto.
    + split; [exact Dest|]. rewrite Bind,Source. split; [exact G|]. split; [exact Head|].
      destruct d as [|n k|rs]; [reflexivity|destruct k|contradiction]; cbn [same_result]; unfold name_eqb; now rewrite term_eqb_refl.
  - intros (out & Dec & _ & Ok). apply Source in Ok as (G & Head & Same). apply same_result_eq in Same. subst d.
    destruct dynamic.
    + destruct (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as (_ & N & Kind).
      split; [exact N|]. split; [exact G|]. split; [exact Head|].
      destruct out as [[[n|]|n]|[|] n|n m]; try contradiction; try easy.
      cbn [binding_of SelectResult.result_binding SelectCall.destination_result]. now destruct (temp_is_w (context x) n).
    + destruct Dec as (dst & -> & Dec). destruct (SelectFastForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as [_ N].
      split; [exact N|]. split; [exact G|]. split; [exact Head|]. destruct dst as [[n|]|n]; try easy.
      cbn [binding_of SelectResult.result_binding SelectCall.destination_result]. now destruct (temp_is_w (context x) n).
Qed.
