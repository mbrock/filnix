(** A call to a function in the same file supplies its argument
    classes during validation. We use those classes to show when the
    caller can enter the callee without moving any stack words. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Semantics Validate.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64EmitAllocation Amd64Compiled Amd64AuditCompiler SelectDriver SelectFamilies
  SelectImportLane SelectInvoke SelectRep SelectReservation.
From Backend Require SelectInvokeItems SelectInvokeSource SelectInvokeDestination SelectDirect
  SelectDirectPlan SelectDirectTarget SelectDirectPacket SelectPacket SelectLocalBudget
  SelectLocalState SelectLocalPrefix SelectMixedWire SelectWire SelectCallSupport LocatedBindings ResultRow ScalarSaved.
From Backend Require SelectHomes SelectInstall SelectDynamicForm SelectParameters Gimso Encode Amd64EncodeLabels.
Import ListNotations.
Local Open Scope Z_scope.

Local Lemma parameters md defs d n args g :
  valid_inst md defs (Call d (Global n) args) = true ->
  find_direct n md = Some (Semantics.Defined g) -> variadic_func g = false ->
  map fst (fn_params g) = map SelectPacket.arg_class args.
Proof.
  intros V D Fixed. pose proof (LocatedBindings.direct_signature n md) as Sig. rewrite D in Sig.
  cbn [valid_inst] in V. unfold func_sig in V. rewrite Sig in V.
  cbn [LocatedBindings.signature sig_variadic sig_params] in V. rewrite Fixed,andb_false_l,orb_false_r in V.
  rewrite !andb_true_iff,Nat.eqb_eq in V. destruct V as [[_ [[Len Test] _]] _].
  change (map fst (fn_params g) = map Validate.arg_class args).
  apply LocatedBindings.classes_equal. rewrite !map_map. symmetry.
  generalize dependent (map (fun p : class * name => eclass (fst p)) (fn_params g)).
  generalize (map (fun a => eclass (Validate.arg_class a)) args).
  induction l as [|x xs IH]; intros [|y ys] L T; try discriminate; [reflexivity|].
  apply andb_true_iff in T as [E Rest]. apply term_eqb_eq in E. cbn in E. subst y.
  f_equal. apply IH; auto.
Qed.

Local Lemma count ps args : map (@fst class name) ps = map SelectPacket.arg_class args ->
  List.length (fast_params ps) = List.length (fast_args args).
Proof.
  revert args. induction ps as [|[k n] ps IH]; intros [|[j v] args] Eq; try discriminate; [reflexivity|].
  cbn [map fst SelectPacket.arg_class] in Eq. injection Eq as <- Tail. specialize (IH args Tail).
  unfold fast_params,fast_args in *. destruct k; cbn [flat_map fst app List.length]; now rewrite IH.
Qed.

(** A direct call bypasses the public entry. This changes the source
    of an argument only when a private entry takes a stack word in
    RSI or RAX. In every other case the ordinary prologue proof
    already accounts for every argument and every [[root]]. *)
Lemma direct_inputs md g pl rc : lower_function (module_symbols md) g = Some pl ->
  variadic_func g = false -> SelectHomes.checked_image g pl rc = true ->
  (match SelectWire.direct_image g pl rc with
   | Some im => SelectWire.direct_check md g pl rc im | None => false end) =
  SelectDynamicForm.private_inputs md g pl rc.
Proof.
  intros Low Fixed Image. unfold SelectDynamicForm.private_inputs.
  destruct ((0 <? SelectHomes.stack_words g) && has_private_entry (entry_plan g pl)) eqn:Loads; [reflexivity|].
  assert (Same : SelectWire.direct_args md g = args_of g /\
    SelectInstall.shim_regs g SelectInstall.Original (shim g pl rc) = Some SelectInstall.Original).
  { destruct (has_private_entry (entry_plan g pl)) eqn:H.
    - rewrite andb_true_r,Z.ltb_ge in Loads.
      assert (No : forall i, ~ In (LocStack i) (inputs g)).
      { intros i At. destruct (SelectMixedWire.wire_layout (fast_params (fn_params g))) as (_ & _ & _ & _ & Slots).
        specialize (Slots i At). change (0 <= i /\ 8*i+8 <= stack_bytes (SelectHomes.stack_words g)) in Slots.
        unfold stack_bytes,sixteen in Slots.
        assert ((SelectHomes.stack_words g+1)/2 < 1) by (apply Z.div_lt_upper_bound; lia). lia. }
      split; [now apply SelectWire.register_args|]. now rewrite (SelectWire.register_shim _ _ _ _ Fixed No Low H).
    - split; [|unfold shim; now rewrite H]. unfold SelectWire.direct_args,SelectWire.direct_mode,args_of. rewrite Low,H.
      f_equal. rewrite <- (map_id (inputs g)) at 2. apply map_ext. intros []; reflexivity. }
  unfold SelectHomes.checked_image,SelectHomes.final_image in Image. rewrite (proj2 Same) in Image.
  fold (SelectWire.direct_image g pl rc) in Image.
  destruct (SelectWire.direct_image _ _ _) as [im|]; [|discriminate].
  rewrite !andb_true_iff in Image. destruct Image as (Saved & Origin & Slots & Params).
  exact (SelectWire.unchanged_inputs _ _ _ _ _ (proj1 Same) Saved Origin Slots Params).
Qed.

(** The first four words always fit in registers. A longer call
    needs room for the stack test even if the two register banks
    together hold every argument. *)
Definition entry md g pl rc ws := (4 < List.length ws)%nat ->
  reservation ws + 16 + Z.max 0 (depth rc) <= stack_slack /\
  SelectDynamicForm.private_inputs md g pl rc = true.

Local Lemma packet md g pl rc args private :
  lower_function (module_symbols md) g = Some pl -> variadic_func g = false ->
  map fst (fn_params g) = map SelectPacket.arg_class args ->
  private = has_private_entry (entry_plan g pl) -> SelectHomes.checked_image g pl rc = true ->
  (packet_target md private g pl rc (fast_args args) = true <-> entry md g pl rc (fast_args args)).
Proof.
  intros Low Fixed K -> Image. unfold packet_target,entry. destruct (Nat.leb _ _) eqn:Short.
  - apply Nat.leb_le in Short. split; [intros _ Bad; lia|]. intros _.
    rewrite <- (count _ _ K) in Short. pose proof (SelectDirectPacket.short_packet _ Short) as Zero.
    destruct (SelectMixedWire.wire_layout (fast_params (fn_params g))) as (_ & _ & _ & _ & Slots).
    assert (No : forall i, ~ In (LocStack i) (inputs g)).
    { intros i At. specialize (Slots i At). lia. }
    destruct (has_private_entry (entry_plan g pl)) eqn:H.
    + now rewrite (SelectWire.register_shim _ _ _ rc Fixed No Low H).
    + unfold shim. now rewrite H.
  - apply Nat.leb_gt in Short. rewrite Bool.eqb_reflx,andb_true_l,andb_true_iff,Z.leb_le.
    rewrite (direct_inputs _ _ _ _ Low Fixed Image). tauto.
Qed.

Local Lemma classes ks : same_classes ks ks = true.
Proof. induction ks as [|k ks IH]; [reflexivity|]. cbn [same_classes]. rewrite IH. now destruct k. Qed.

Local Lemma returns d : same_return (result_ret d) (result_ret d) = true.
Proof. destruct d as [|n k|ks]; [reflexivity|now destruct k|apply classes]. Qed.

Definition policy md g pl rc d ws :=
  setjmp_func g = false /\ fn_ret g = result_ret d /\
  (local_objects g = [] \/ SelectLocalState.local_return (fn_ret g) = true) /\ entry md g pl rc ws.

Local Lemma callee md g pl rc tag args d rest :
  valid md = Some true -> In (IFunc g) md ->
  find_direct (fn_name g) md = Some (Semantics.Defined g) -> variadic_func g = false ->
  lower_function (module_symbols md) g = Some pl -> allocated_context (module_symbols md) g pl = Some rc ->
  map fst (fn_params g) = map SelectPacket.arg_class args ->
  SelectInvokeSource.accepts (TImplementation (fn_name g) tag) rest d ->
  (pl_return pl = Registers -> setjmp_func g = false -> SelectHomes.checked_image g pl rc = true) ->
  let private := is_atom "local"%string (fn_linkage g) in
  let target := if private then private_label (name_text (fn_name g)) else impl_symbol tag (name_text (fn_name g)) in
  (setjmp_func g = false -> String.eqb (SelectCallee.body_label g pl rc) target =
    match pl_return pl with Registers => true | Buffer _ => negb private end) ->
  (scalar_target md private target (fn_name g) args (result_ret d) = true <->
    policy md g pl rc d (fast_args args)).
Proof.
  intros V G D Fixed Low C K Acc Image private target Label.
  unfold scalar_target,policy,fixed_target. rewrite D,Low,C,(SelectLocalBudget.target _ _ _ _ _ V G Low C),Fixed,K,classes.
  assert (Locals : no_local_objects g = true <-> local_objects g = []).
  { unfold no_local_objects. destruct (local_objects g); intuition congruence. }
  rewrite !andb_true_iff,orb_true_iff,Locals,negb_true_iff.
  assert (Result : same_return (fn_ret g) (result_ret d) = true <-> fn_ret g = result_ret d).
  { split; [apply same_return_eq|intros ->; apply returns]. }
  rewrite Result.
  assert (Fields : fn_ret g = result_ret d -> pl_return pl = Registers /\ private = has_private_entry (entry_plan g pl)).
  { intro R. assert (P : return_protocol (fn_ret g) = Some Registers) by (rewrite R; destruct Acc; reflexivity).
    unfold lower_function in Low. rewrite P in Low.
    repeat match type of Low with (match ?x with _ => _ end) = _ => destruct x; [|discriminate] end.
    injection Low as <-. split; [reflexivity|]. unfold has_private_entry,entry_plan,share_param_lowers.
    destruct (shared_flights g); cbn [pl_linkage pl_return]; now rewrite andb_true_r. }
  pose proof (fun R Plain => packet _ _ _ _ _ _ Low Fixed K (proj2 (Fields R)) (Image (proj1 (Fields R)) Plain)) as Inputs.
  split.
  - intros [[[[[[Local Plain] _] _] R] _] Packet].
    exact (conj Plain (conj R (conj Local (proj1 (Inputs R Plain) Packet)))).
  - intros (Plain & R & Local & Packet). rewrite (Label Plain),(proj1 (Fields R)).
    apply (proj2 (Inputs R Plain)) in Packet. intuition.
Qed.

(** A caller with local objects must finish declaring them before
    the call. The result determines whether a source location marker
    may follow the call. *)
Theorem implementation md os x j eb off idx acts n tag q ws {pad obj} :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  Encode.encode_lines pad (output_lines os) = inl obj ->
  In x (items md) -> action x = Instruction j eb off (EPlain idx (PAbi acts)) ->
  In (AInvoke (TImplementation n tag) q ws) acts ->
  exists b d args rest g pl rc,
    nth_error (fn_blocks (fn x)) j = Some b /\
    SelectDirect.call_suffix b eb off = Call d (Global n) args :: rest /\
    fast_args args = ws /\ forallb (mixed_argument x) args = true /\
    find_direct n md = Some (Semantics.Defined g) /\
    lower_function (module_symbols md) g = Some pl /\ allocated_context (module_symbols md) g pl = Some rc /\
    forall locals, fam_call_for locals md x = true <->
      (local_objects (fn x) = [] \/ locals = true /\ SelectLocalPrefix.declarations rest = []) /\
      SelectInvokeSource.accepts (TImplementation n tag) rest d /\
      policy md g pl rc d ws.
Proof.
  intros V Built Enc M A Inv.
  destruct (SelectDirectPlan.local_call _ _ _ _ _ _ _ _ _ _ _ _ V Built M A Inv)
    as (g & pl & rc & G & <- & D & Fixed & Low & C & _ & Label).
  assert (Compiled : Gimso.compiles_to_amd64 md (output_lines os))
    by (exists os; exact (conj Built (conj eq_refl (Amd64EncodeLabels.encode_lines_unique _ _ _ Enc)))).
  pose proof (SelectParameters.ordinary _ _ _ _ _ _ _ V Compiled Enc G Low C Fixed) as Image.
  destruct (SelectInvokeDestination.source _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (Frame & Align & b & d & args & rest & B & S & W & Mixed & Test).
  destruct (SelectInvokeItems.source_at _ _ _ _ _ _ _ _ _ _ V M A Inv)
    as (_ & Caller & _ & _ & b' & d' & args' & sig & c & rest' & B' & S' & _ & Valid & _).
  rewrite B in B'. injection B' as <-. rewrite S in S'. injection S' as <- <- <-.
  pose proof (parameters _ _ _ _ _ _ Valid D Fixed) as K.
  exists b,d,args,rest,g,pl,rc. split; [exact B|]. split; [exact S|]. split; [exact W|].
  split; [exact Mixed|]. split; [exact D|]. split; [exact Low|]. split; [exact C|]. intro locals.
  subst ws. unfold fam_call_for. rewrite A,B.
  assert (Local : (no_local_objects (fn x) || (locals && done_call b eb off)) = true <->
    local_objects (fn x) = [] \/ locals = true /\ SelectLocalPrefix.declarations rest = []).
  { unfold no_local_objects,done_call. rewrite S,orb_true_iff,andb_true_iff.
    change (SelectLocalPrefix.declarations (Call _ _ _ :: rest)) with (SelectLocalPrefix.declarations rest).
    destruct (local_objects (fn x)),(SelectLocalPrefix.declarations rest); intuition congruence. }
  assert (Mode : setjmp_func g = false -> private_callee (context x) (fn_name g) = is_atom "local"%string (fn_linkage g)).
  { intro Plain. unfold private_callee. rewrite (SelectDirectTarget.symbols _ _ _ _ Caller),(ResultRow.own_symbol _ _ V G).
    cbn [ResultRow.entry_of fe_linkage fe_setjmp]. now rewrite Plain,andb_true_r. }
  split.
  - destruct (decode_scalar _) as [[[[[i out] name] s] xs]|] eqn:Dec; [|discriminate].
    rewrite !andb_true_iff. intros [[[[[[[L _] _] Dest] _] _] Source] Target].
    pose proof (decode_spec _ _ _ _ _ _ Dec) as E. injection E as I Acts. subst i acts.
    cbn [In] in Inv. destruct Inv as [Bad|[Bad|[Hit|[Bad|[Bad|Bad]]]]]; try discriminate; [|contradiction].
    injection Hit as -> -> _ _.
    pose proof (ScalarSaved.direct_source_spec _ _ _ _ _ Source) as (raw & Eq & _).
    rewrite S in Eq. injection Eq as Bind Args Tail. subst xs.
    assert (T : type_of (context x) out = result_ret d).
    { rewrite Bind. destruct out as [[[a|]|a]|p a|a u]; reflexivity. }
    assert (Acc : SelectInvokeSource.accepts (TImplementation (fn_name g) tag) rest d).
    { apply Test. exists out. exact (conj (eq_sym Bind) (conj T (conj eq_refl (conj Source Dest)))). }
    destruct (target_spec _ _ _ _ _ _ Target) as (h & p & r & Lookup & Plain & _).
    rewrite D in Lookup. injection Lookup as <-. rewrite (Mode Plain) in Target,Label. rewrite T in Target.
    exact (conj (proj1 Local L) (conj Acc (proj1 (callee _ _ _ _ _ _ _ _ V G D Fixed Low C K Acc Image Label) Target))).
  - intros (L & Acc & Policy). destruct (proj1 Test Acc) as (out & Bind & T & Dec & Source & Dest).
    rewrite Dec,Frame,Align,Z.eqb_refl,Dest,Mixed,Source,T. rewrite (Mode (proj1 Policy)) in Label |- *.
    rewrite (SelectCallSupport.checked_support _ _ _ Mixed),(proj2 Local L).
    exact (proj2 (callee _ _ _ _ _ _ _ _ V G D Fixed Low C K Acc Image Label) Policy).
Qed.
