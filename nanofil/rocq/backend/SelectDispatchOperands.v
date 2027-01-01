(** The caller reads the pointer as well as the argument packet.
    Allocation must retain each of those values. The check itself
    defines a proof that needs no machine storage. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate Dominance.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Lowering Amd64Compiled Located LocatedAllocation
  SelectLayout SelectDriver SelectOperands SelectFamilies SelectWindows SelectInvoke
  SelectImportPacket SelectVariadicDepth SelectRep.
From Backend Require SelectInvokeItems SelectInvokeArguments SelectInvokeSource SelectDispatchItems
  SelectJumpInput SelectFusedChecks SelectPacket LocatedAbi LocatedBindings LocatedFrameDemand
  SelectForwardTrace SelectFastForm.
Import ListNotations.

Local Lemma material sy f pl eb idx acts p sig q c size cells need results args n h d :
  lower_function sy f = Some pl -> In eb (allocated_blocks pl) -> In (EPlain idx (PAbi acts)) (eb_insts eb) ->
  In (ADispatch p sig q (fast_args args) c size cells need results) acts -> SelectPacket.unpack (fast_args args) = Some args ->
  lower_inst sy [] nm_empty (FCall d p args) = Some (PAbi acts) ->
  In (Tmp n) (p :: map arg_value args) -> In (n,h) (function_temps f) -> proof_class h = false ->
  In n (materialized f (allocated_blocks pl)).
Proof.
  intros Low B I Inv U Plan Arg Def Class.
  assert (Read : In n (value_temps (p :: map arg_value args))).
  { apply in_flat_map. exists (Tmp n). split; [exact Arg|now left]. }
  pose proof B as Block. rewrite allocated_blocks_map in Block. apply in_map_iff in Block as (pb & E & Member).
  pose proof I as Inst. rewrite <- E in Inst. pose proof (proj1 (block_bound n _ pb nm_empty) idx _ Inst) as Op.
  apply (SelectFusedChecks.material_plan _ _ _ n h _ _ Low Member Op); [| |exact Def|exact Class].
  - intros payload reads fi L.
    destruct (SelectDispatchItems.origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ L Inv) as (r & xs & -> & S & _ & W & _).
    destruct (SelectDispatchItems.signature_of _ _ _ S) as [tag T].
    pose proof (SelectInvokeItems.unpack _ _ _ T) as X. rewrite W,U in X. injection X as <-. exact Read.
  - apply (retained_definition n _ _ _ _ B I).
    exact (proj2 (proj2 (LocatedAbi.dispatch_preserves _ _ _ _ _ _ _ Plan)) n Read).
Qed.

Theorem operands md x j eb off idx acts p sig q ws c size cells need results :
  valid md = Some true -> In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (ADispatch p sig q ws c size cells need results) acts ->
  pointer_source x p = true /\ exists args, SelectPacket.unpack ws = Some args /\ forallb (mixed_argument x) args = true.
Proof.
  intros V M A Inv.
  destruct (SelectDispatchItems.source_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (F & C & _ & _ & _ & b & a & d & args & gap & rest & _ & _ & _ & _ & _ & Ptr & Ok & S & _ & W & U & _ & _ & _ & _ & Plan).
  subst ws. destruct (SelectInvokeArguments.site _ _ _ _ _ _ M A) as (Low & B & I).
  assert (Use : forall k v, In v (p :: map arg_value args) -> valid_use (temp_defs (fn x)) k v = true ->
    forall z, class_digit k = Some z -> mixed_argument x (Arg k v) = true).
  { intros k v Arg Uses z K. destruct v as [n|i|g]; [|destruct k; discriminate || reflexivity|discriminate].
    unfold valid_use in Uses. destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
    destruct (lookup_some_in _ _ _ _ E) as (y & Name & Def). apply name_eqb_true in Name. subst y.
    assert (Class : proof_class h = false) by (destruct k,h; discriminate || reflexivity).
    pose proof (material _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low B I Inv U (Plan [] nm_empty) Arg
      (LocatedBindings.inventory_in _ _ Def) Class) as Keep.
    destruct (SelectJumpInput.home _ _ x V F Low C _ _ Def Class Keep) as [Word Root].
    destruct k,h; try discriminate; cbn [mixed_argument argument_ok]; unfold integer_source,pointer_source;
      rewrite Word; try reflexivity.
    - apply orb_true_iff. now right.
    - now rewrite (Root eq_refl). }
  split; [exact (Use P p (or_introl eq_refl) Ptr _ eq_refl)|]. exists args. split; [exact U|].
  apply andb_true_iff in Ok as [_ Uses]. destruct (SelectDispatchItems.signature_of _ _ _ S) as [tag T].
  apply forallb_forall. intros [k v] J. destruct (SelectInvokeArguments.digit _ _ _ _ T J) as [z K].
  apply forallb_forall with (x:=Arg k v) in Uses; [|exact J].
  exact (Use k v (or_intror (in_map arg_value _ _ J)) Uses z K).
Qed.

(** A numeric signature bounds the packet even when every pointer
    takes two words. Only single precision needs a different sender. *)
Lemma packet x d args sig : call_signature d args = Some sig -> Z.eqb sig never_signature = false ->
  forallb (mixed_argument x) args = true ->
  (dynamic_packet x args = true <-> forall a, In a args -> arg_class a <> Single).
Proof.
  intros S N Mixed. assert (Count : (length args <= 32)%nat).
  { unfold call_signature,signature in S. destruct (word_codes _ _) as [c|]; [|discriminate].
    destruct (_ && _)%bool eqn:Small in S.
    - apply andb_true_iff in Small as [Len _]. rewrite Z.leb_le,Zlength_correct,length_map in Len. lia.
    - injection S as <-. now rewrite Z.eqb_refl in N. }
  destruct (mixed_depth _ Count) as (Pop & Alloc & Bound). unfold promotion_depth,import_pop in *.
  unfold dynamic_packet,stack_slack. rewrite (proj2 (Nat.leb_le _ _) Count),andb_true_l,andb_true_iff,Z.leb_le,forallb_forall.
  split.
  - intros [H _] [k v] I. specialize (H _ I). destruct k; discriminate.
  - intro H. split; [|lia]. intros [k v] I. specialize (H _ I). apply forallb_forall with (x:=Arg k v) in Mixed; [|exact I].
    destruct k; now try exact Mixed.
Qed.

Lemma fast_packet x args : forallb (mixed_argument x) args = true ->
  (packet_ok x args = true <-> (length (fast_args args) <= 4)%nat /\
    forall a, In a args -> arg_class a <> Single /\ arg_class a <> Double).
Proof.
  intro Mixed. unfold packet_ok. rewrite andb_true_iff,Nat.leb_le,forallb_forall.
  split; intros [Len H]; split; try exact Len; intros [k v] J; specialize (H _ J).
  - destruct k; split; discriminate.
  - apply forallb_forall with (x:=Arg k v) in Mixed; [|exact J]. destruct H as [S D].
    destruct k; now try exact Mixed.
Qed.

(** The selector requires adjacency on both sides of the call.
    The ghost home and the argument comparison follow from the source. *)
Lemma source md x b a p gap d args rest r : valid md = Some true -> In (IFunc (fn x)) md ->
  In b (fn_blocks (fn x)) -> In (Let a F CheckFunction [Tmp p]) (b_insts b) -> prepared_insts gap = [] ->
  (SelectFastForm.source_ok (Let a F CheckFunction [Tmp p] :: gap ++ RawCall d (Tmp a) args :: rest)
    (placement_of x) r p args = true <-> gap = [] /\ real_head rest /\ same_result d r = true).
Proof.
  intros V M B I Gap. destruct gap as [|i gap].
  2: { destruct i; try discriminate; split; [discriminate|intros [Bad _]; discriminate]. }
  assert (Def : In (a,F) (temp_defs (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. eexists. split; [exact I|now left]. }
  pose proof (LocatedBindings.inventory_in _ _ Def) as Member.
  assert (Ghost : pm_home (placement_of x) a = HGhost a false).
  { cbn [placement_of allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
    exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ (valid_function_temps _ _ V M) H (or_intror eq_refl) Member). }
  assert (Temp : has_temp x a F = true).
  { apply existsb_exists. exists (a,F). split; [exact Member|]. cbn. unfold name_eqb. now rewrite term_eqb_refl. }
  cbn [app SelectFastForm.source_ok]. unfold has_temp in Temp. rewrite Ghost,SelectForwardTrace.same_home_refl,Temp,
    SelectInvokeSource.arguments. unfold name_eqb. rewrite !term_eqb_refl. cbn [andb]. rewrite !andb_true_r,andb_true_iff.
  destruct rest as [|i rest]; [|destruct i]; cbn [real_head]; intuition discriminate.
Qed.
