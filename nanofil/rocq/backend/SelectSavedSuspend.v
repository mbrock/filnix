(** A buffered call must suspend the caller at the instruction after
    the call. We identify the callee from the emitted implementation
    label and bind its parameters to the words that cross the call. *)
From Stdlib Require Import List String ZArith Bool Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi Layout EmitInst EmitObject Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Labels Amd64File Amd64LoopGuard Amd64AuditWorld
  Amd64AuditCompiler Amd64AuditInterface Amd64Compiled Amd64Survives Amd64StaticUsesLines Amd64AllocatedHome
  Located LocatedTyped LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectStack SelectReturn
  SelectLayout SelectDriver SelectWindows SelectInv SelectCopy SelectEntry SelectHomes SelectInstall
  SelectPacket SelectMixed SelectCall ResultArea ResultExit SelectTerms SelectLiveness Amd64EmitStack Amd64Asm Amd64Step Amd64Checks.
From Backend Require Amd64ByteOpenLookup LocatedBindings ResultRow SelectCallee SelectPollStep SelectTyped
  SelectFamilies SelectRetained SelectRuntime SelectSavedSend SelectSavedProgress SelectSavedBody SelectSavedBuffer
  SelectSuspended SelectPollPath SelectOperands SelectJumpInput LocatedAbi LocatedBranch Amd64Lowering.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Module P := SelectSavedProgress.
Module B := SelectSavedBody.

Definition actions g tag n args ch := [AOrigin;AReserveResult (Buffer n);
  AInvoke (TImplementation (fn_name g) tag) (Buffer n) (fast_args args);
  AResult (Buffer n) ch;AReleaseResult (Buffer n)].

(** The validator compares lists of encoded classes. Its length check
    rules out a match on just the shorter of the two lists. *)
Lemma fixed_classes md types g res args : validated md -> In (IFunc g) md -> variadic_func g = false ->
  Validate.valid_inst md types (Call res (Global (fn_name g)) args) = true ->
  map fst (fn_params g) = map arg_class args.
Proof.
  intros V Member Fixed Ok. pose proof (LocatedBindings.direct_signature (fn_name g) md) as Sig.
  rewrite (Amd64ByteOpenLookup.valid_member_direct _ _ V Member) in Sig.
  cbn [Validate.valid_inst] in Ok. unfold Validate.func_sig in Ok. rewrite Sig in Ok.
  cbn [LocatedBindings.signature Validate.sig_variadic Validate.sig_params] in Ok. rewrite Fixed in Ok.
  rewrite andb_false_l,orb_false_r,!andb_true_iff,Nat.eqb_eq in Ok.
  destruct Ok as [[_ [[Len Eq] _]] _]. apply LocatedBindings.classes_equal. rewrite !map_map.
  revert Len Eq. generalize (fn_params g). induction args as [|x xs IH]; intros [|y ys] Len Eq; try discriminate; auto.
  apply andb_true_iff in Eq as [E Rest]. apply term_eqb_eq in E. cbn [fst snd] in E.
  cbn [map]. f_equal; [symmetry; exact E|]. apply IH; [now injection Len|exact Rest].
Qed.

Lemma implementation md g pl args res payload reads tag n ch : let sy := module_symbols md in
  validated md -> In (IFunc g) md -> lower_function sy g = Some pl ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) = Some (PAbi (actions g tag n args ch)) ->
  variadic_func g = false /\ pl_sig pl = tag.
Proof.
  intros sy V Member Plan Lower. unfold sy in *. cbn [lower_inst] in Lower.
  destruct (call_symbol_signature _ _) as [sig|]; [|discriminate].
  unfold direct_target in Lower. rewrite (ResultRow.own_symbol _ _ V Member) in Lower.
  cbn [ResultRow.entry_of fe_variadic fe_sig] in Lower.
  destruct (negb _ && _) eqn:Use; [|destruct (Abi.fast_result _); [destruct (small_copy _ _ _ _)|]; discriminate].
  apply andb_true_iff in Use as [Fixed _]. split; [now apply negb_true_iff|].
  destruct (Abi.signature _ _) as [sg|] eqn:Sig; [|discriminate].
  destruct (Abi.fast_result _) as [[proto channels]|]; [|discriminate].
  destruct (small_copy _ _ _ _); [discriminate|]. injection Lower. intros. subst tag.
  unfold lower_function in Plan. rewrite Sig in Plan.
  repeat match type of Plan with context [match ?x with Some _ => _ | None => _ end] => destruct x; [|discriminate] end.
  injection Plan as <-. reflexivity.
Qed.

(** The same direct call picks the IR definition and the entry in
    the assembly file. The callee plan determines the result size. *)
Theorem target md ge os g res args payload reads tag n ch types : let sy := module_symbols md in
  validated md -> ge_module ge = md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> In (IFunc g) md -> setjmp_func g = false ->
  Validate.valid_inst md types (Call res (Global (fn_name g)) args) = true ->
  lower_inst sy payload reads (FPlain (Call res (Global (fn_name g)) args)) = Some (PAbi (actions g tag n args ch)) ->
  find_fn ge (fn_name g) = Some (Semantics.Defined g) /\ variadic_func g = false /\
  map fst (fn_params g) = map arg_class args /\ 0 <= n /\
  exists first bs i pl rc, fn_blocks g = first::bs /\ lower_function sy g = Some pl /\
    allocated_context sy g pl = Some rc /\ pl_return pl = Buffer n /\ listing os i g pl rc /\
    In (Item i g pl rc Entry) (items md) /\
    label_pc (output_lines os) (impl_symbol tag (name_text (fn_name g))) = Some (start os (Item i g pl rc Entry)).
Proof.
  intros sy V Env Built Unique Member Plain Ok Lower.
  destruct (In_nth_error _ _ Member) as (i & At).
  destruct (emitted_listing _ _ _ _ Built At Plain) as (pl & rc & Plan & Ctx & Listed).
  destruct (implementation _ _ _ _ _ _ _ _ _ _ V Member Plan Lower) as [Fixed Tag].
  pose proof (ResultRow.callee_agrees _ _ _ _ _ _ _ _ (fn_name g) tag n (fast_args args) _ V Member Ok Lower
    ltac:(right; right; now left) Plan) as Ret.
  assert (Count : 0 <= n).
  { destruct (proj1 (ResultRow.large_result md g n V Member) ltac:(now rewrite (ResultRow.plan_return _ _ _ Plan),Ret))
      as (ks & _ & [E|[E|[E|[]]]]); injection E; lia. }
  split; [unfold find_fn; now rewrite Env,(Amd64ByteOpenLookup.valid_member_direct _ _ V Member)|].
  split; [exact Fixed|]. split; [exact (fixed_classes _ _ _ _ _ V Member Fixed Ok)|]. split; [exact Count|].
  pose proof (ResultRow.valid_member _ _ V Member) as Valid. unfold Validate.valid_func in Valid.
  destruct (fn_blocks g) as [|b bs]; [discriminate|]. exists b,bs,i,pl,rc.
  split; [reflexivity|]. split; [exact Plan|]. split; [exact Ctx|]. split; [exact Ret|]. split; [exact Listed|].
  split; [apply item_origin; exists i,g,pl,rc; repeat split; try assumption; now left|].
  pose proof (SelectCallee.public_target _ _ _ _ _ Listed Unique) as Label.
  now rewrite Tag,(SelectPollStep.context_name _ _ _ _ Plan Ctx) in Label.
Qed.

(** A pointer contributes both an address and a [[lower]]. We keep
    the caller's evidence about the lower rather than assuming that
    the callee already has permission to use it. *)
Lemma bind_packet rc s u e R args xs zs g n env : mixed rc s u e R args xs zs ->
  map fst (fn_params g) = map arg_class args ->
  Forall2 (fun wl z => arrived env (word_class (fst wl)) (snd wl) z)
    (combine (fast_args args) (P.lanes_for n (fast_params (fn_params g)))) zs ->
  paired env (fun loc cap => exists lw, incoming env loc = Some lw /\ R lw cap) (B.actual g n) (bindings g xs).
Proof.
  intros Given Params All. unfold B.actual,bindings. fold (P.lanes_for n (fast_params (fn_params g))).
  set (root := fun loc cap => exists lw, incoming env loc = Some lw /\ R lw cap).
  enough (forall src init, paired env root src init -> paired env root
    (sources (fn_params g) (P.lanes_for n (fast_params (fn_params g))) src)
    (fold_left (fun e px => put (snd (fst px)) (snd px) e) (combine (fn_params g) xs) init)) as Bind
    by (apply Bind; now intros y).
  revert Params All. generalize (P.lanes_for n (fast_params (fn_params g))). generalize (fn_params g).
  induction Given; intros [|[k' y] ps] ls Eq Lines src0 init Old; try discriminate.
  - exact Old.
  - injection Eq as -> Tail. destruct ls as [|loc ls]; destruct k; try discriminate; injection H as <-;
      inversion Lines as [|l z more zs' Word Rest]; subst; cbn [sources combine fold_left fst snd].
    all: eapply IHGiven; [exact Tail|exact Rest|apply paired_put; [exact Old|]]; try exact Word.
    cbn [describes]. cbn [arrived fst snd word_class] in Word. rewrite Word. cbn [option_map SelectMoves.width]. now rewrite wrap_wrap.
  - injection Eq as -> Tail. destruct ls as [|addr [|low ls]]; inversion Lines as [|l z more zs' Word Rest]; subst;
      inversion Rest as [|l z tail ys Lower End]; subst. cbn [sources combine fold_left fst snd].
    eapply IHGiven; [exact Tail|exact End|apply paired_put; [exact Old|]]. split; [exact Word|now exists lw].
Qed.

(** A buffered call always emits a release after the call. This puts
    the saved PC inside the file, even when the arguments fit entirely
    in registers. The linker's inverse map therefore recovers it. *)
Lemma resume {rt code} (a : addresses rt code) pc rc b idx g tag n args ch :
  let call := (pc + List.length (SelectSavedSend.setup rc n (fast_args args)))%nat in
  placed_at code pc (flat_map (raction_lines rc b idx) (actions g tag n args ch)) ->
  (S call < List.length code)%nat /\ line_at a (address_of a (S call)) = Some (S call).
Proof.
  intros call Here. unfold actions in Here. rewrite ResultArea.direct_lines in Here.
  fold (SelectSavedSend.setup rc n (fast_args args)) in Here.
  set (ls := SelectSavedSend.setup rc n (fast_args args)) in *. unfold call.
  assert (At : nth_error code (pc + List.length ls) = Some (area_call (fn_name g) tag)).
  { apply Here. rewrite nth_error_app2,Nat.sub_diag by lia. reflexivity. }
  assert (Bound : (S (pc + List.length ls) < List.length code)%nat).
  { rewrite <- Nat.add_succ_r. apply nth_error_Some.
    match type of Here with placed_at _ _ ?lines =>
      assert (Inside : nth_error lines (S (List.length ls)) <> None) by
        (apply nth_error_Some; rewrite !length_app; cbn [List.length]; lia);
      destruct (nth_error lines (S (List.length ls))) as [line|] eqn:E; [now rewrite (Here _ _ E)|contradiction]
    end. }
  split; [exact Bound|]. exact (Amd64File.returns_to _ _ a _ _ _ At Bound).
Qed.

(** Each input word names its source before the caller assigns it to
    a register or stack slot. Following that name back through lowering
    shows that fusion could not discard the temporary's definition. *)
Lemma original_read sy payload reads fi g tag n args ch t :
  lower_inst sy payload reads fi = Some (PAbi (actions g tag n args ch)) ->
  In t (Validate.value_temps (map Validate.arg_value args)) -> In t (finst_uses fi).
Proof.
  intros Step Read. apply LocatedAbi.fast_reads in Read. rewrite LocatedBranch.word_reads in Read.
  cbn [rev app] in Read. unfold lower_inst in Step. repeat match type of Step with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate.
  destruct (small_copy _ _ _ _); [discriminate|]. injection Step. intros.
  match goal with H : fast_args ?xs = fast_args args |- _ =>
    rewrite <- H in Read; change (In t (Validate.value_temps (map Validate.arg_value xs))); rename xs into actual
  end.
  clear -Read. unfold fast_args in Read. induction actual as [|[k v] tail IH]; [contradiction|].
  destruct k,v; cbn [flat_map map word_uses Validate.value_temps Validate.arg_value app In] in *; intuition.
Qed.

Lemma checked_inputs md x eb idx g tag n args ch res payload reads :
  validated md -> plain_module md -> no_dropped_reads md -> In x (items md) ->
  In eb (allocated_blocks (lowered x)) -> In (EPlain idx (PAbi (actions g tag n args ch))) (eb_insts eb) ->
  Validate.valid_inst md (Validate.temp_defs (fn x)) (Call res (Global (fn_name g)) args) = true ->
  lower_inst (module_symbols md) payload reads (FPlain (Call res (Global (fn_name g)) args)) = Some (PAbi (actions g tag n args ch)) ->
  forallb (SelectFamilies.mixed_argument x) args = true.
Proof.
  intros V Plain Keep X Block Item Ok Lower. destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _).
  apply nth_error_In in Member. cbn [Validate.valid_inst] in Ok. apply andb_true_iff in Ok as [_ Uses].
  assert (Digits : exists ds, all_some class_digit (map arg_class args) = Some ds).
  { cbn [lower_inst] in Lower. unfold call_symbol_signature,call_signature,Abi.signature,word_codes in Lower.
    destruct (ret_kinds _); [|discriminate]. destruct (all_some class_digit _); [|discriminate].
    destruct (all_some class_digit _) as [ds|]; [now exists ds|discriminate]. }
  destruct Digits as [ds Digits]. apply forallb_forall. intros [k v] Arg.
  destruct (Amd64Lowering.all_some_in _ _ _ k Digits (in_map arg_class _ _ Arg)) as (digit & Kind & _).
  pose proof (proj1 (forallb_forall _ _) Uses _ Arg) as Use.
  destruct v as [t|z|glob]; [|destruct k; discriminate || reflexivity|discriminate].
  cbn [Validate.arg_value Validate.arg_class] in Use. unfold Validate.valid_use in Use.
  destruct (lookup _ _) as [h|] eqn:E; [|discriminate].
  destruct (lookup_some_in _ _ _ _ E) as (q & Name & Def). apply name_eqb_true in Name. subst q.
  assert (Class : Validate.proof_class h = false) by (destruct k,h; discriminate || reflexivity).
  assert (Read : In t (Validate.value_temps (map Validate.arg_value args))).
  { apply in_flat_map. exists (Tmp t). split; [exact (in_map Validate.arg_value _ _ Arg)|now left]. }
  assert (Home : In t (materialized (fn x) (allocated_blocks (lowered x)))).
  { apply (SelectOperands.read_materialized _ _ _ _ _ _ Plain Keep Member Plan Ctx (LocatedBindings.inventory_in _ _ Def) Class).
    intros fs pay Fuse All. split.
    - rewrite Amd64EmitAllocation.allocated_blocks_map in Block. apply in_map_iff in Block as (pb & <- & Bp).
      pose proof (proj1 (SelectOperands.block_bound t _ pb nm_empty) _ _ Item) as I.
      destruct (Amd64Lowering.all_some_out _ _ _ _ All Bp) as (fb & Found & L).
      unfold lower_block in L. destruct (all_some _ _) as [pis|] eqn:Run in L; [|discriminate]. injection L as <-.
      destruct (Amd64Lowering.all_some_out _ _ _ _ Run I) as (fi & Here & Step).
      apply in_flat_map. exists fb. split; [exact Found|]. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists fi. split; [exact Here|]. eapply original_read; eassumption.
    - apply (SelectOperands.retained_definition t _ _ _ _ Block Item).
      exact (proj2 (proj2 (LocatedAbi.direct_preserves _ _ _ _ _ _ _ Lower)) t Read). }
  destruct (SelectJumpInput.home _ _ x V Member Plan Ctx _ _ Def Class Home) as [Word Root].
  destruct k,h; try discriminate; cbn [SelectFamilies.mixed_argument SelectFamilies.argument_ok];
    unfold SelectFamilies.pointer_source,SelectFamilies.integer_source; rewrite Word; try reflexivity.
  - apply orb_true_iff. now right.
  - now rewrite (Root eq_refl).
Qed.

Section Call.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  (rt : linkage) (a : addresses rt (output_lines os)) (ge : genv).
Let lo := layout_of md.

Lemma mixed_at x c s st locals cs b lead res g args rest m fuel u :
  let call := Call res (Global (fn_name g)) args in
  let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
  let roots := fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap in
  program_ok md ge -> In x (items md) -> SelectRuntime.ready w md c -> reached md ge c l ->
  active_frame w md os a c s l u -> prepared_insts lead = [] ->
  forallb (SelectFamilies.mixed_argument x) args = true ->
  exists xs zs, mixed (context x) s u (view (lo_place lo (fn x)) st) roots args xs zs.
Proof.
  intros call l roots (Valid & Plain & Reads & Env) X Ready Path State Skip Inputs.
  assert (Typed : forall outer here, SelectRuntime.ready w md outer -> reached md ge outer here -> located_operands lo here).
  { intros outer here R (tick & init & first & Neg & Start & Run).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ R))) Start
      (SelectTyped.typed_call w md Valid ge outer tick init first Env R Neg Start) here Run). }
  pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip) as Loc.
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Loc) as [AtCall _].
  exact (SelectFamilies.packet_at_call w md os a ge false false Typed x c s st locals cs b lead call rest m fuel u args true
    X Ready State AtCall Inputs (incl_refl _)
    ltac:(intros K ro Active; exact (proj2 (proj2 (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Path Loc Active))))).
Qed.

(** The machine saves the address of the first line after the call.
    The IR saves the remaining instructions of the same block. Both
    executions enter the callee with the same argument values. *)
Theorem suspend {result : FileCall.exit_contract} x outer parent st locals cs b pre lead res g args rest m fuel u
    eb idx payload reads tag n ch pc :
  let call := Call res (Global (fn_name g)) args in
  let l := at_inst (fn x) st locals cs (b_label b) (lead ++ call::rest) (b_jump b) m fuel in
  let saved := mkLFrame (fn x) st locals None (Exec (b_label b) rest (b_jump b)) in
  let roots := fun lw cap => forall K ro, SelectRetained.active_demands w md outer l u K ro ->
    SelectRuntime.home_lower w K m ro u lw cap in
  let rc := context x in let ws := fast_args args in let lines := SelectSavedSend.setup rc n ws in
  let site := (pc + List.length lines)%nat in let name := impl_symbol tag (name_text (fn_name g)) in
  program_ok md ge -> force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In (IFunc g) md -> setjmp_func g = false -> In x (items md) -> In b (fn_blocks (fn x)) ->
  b_insts b = pre ++ lead ++ call::rest -> prepared_insts lead = [] ->
  In eb (allocated_blocks (lowered x)) -> In (EPlain idx (PAbi (actions g tag n args ch))) (eb_insts eb) ->
  lower_inst (module_symbols md) payload reads (FPlain call) = Some (PAbi (actions g tag n args ch)) ->
  placed_at (output_lines os) pc (flat_map (raction_lines rc (eb_label eb) (Text.decimal idx)) (actions g tag n args ch)) ->
  rc_framed rc = true -> buffer_bytes n + packet n ws + 8 <= stack_slack ->
  (forall pl r, lower_function (module_symbols md) g = Some pl -> allocated_context (module_symbols md) g pl = Some r ->
    exists im, SelectSavedBuffer.image_for g pl r = Some im /\
      parameters im (allocated_placement g pl r) (B.actual g n) (incoming_registers pl) = true) ->
  SelectRuntime.ready w md outer -> backed outer u -> reached md ge outer l ->
  active_frame w md os a outer (call_machine parent) l u ->
  exists xs zs first bs i pl r im,
    mixed rc (call_machine parent) u (view (lo_place lo (fn x)) st) roots args xs zs /\
    fn_blocks g = first::bs /\ lower_function (module_symbols md) g = Some pl /\
    allocated_context (module_symbols md) g pl = Some r /\ pl_return pl = Buffer n /\ listing os i g pl r /\
    SelectSavedBuffer.image_for g pl r = Some im /\ packet n ws = packet n (fast_params (fn_params g)) /\
    In (Item i g pl r Entry) (items md) /\
    label_pc (output_lines os) name = Some (start os (Item i g pl r Entry)) /\
    fragment result a parent ge lo (fun dest next child =>
      let inner := mkFunctionCall name g xs m child in
      dest = Some (Named name) /\
      next = entry_state g (B.initial_store rt inner n pl r im) first ((saved,mkPending res None)::cs) m fuel /\
      lstep ge lo (at_inst (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel) next /\
      line_at a (caller_pc child) = Some (S site) /\
      (exists v, passes a lines u v /\ file_decode (output_lines os) (area_call (fn_name g) tag) = Some (Direct (start os (Item i g pl r Entry))) /\
        forall h, file_step a h site (area_call (fn_name g) tag) v = Some (Go (start os (Item i g pl r Entry)),child)) /\
      forall env, initial env = taken child -> paired env (fun loc cap => exists lw, incoming env loc = Some lw /\ roots lw cap)
        (B.actual g n) (bindings g xs)) (lines ++ [area_call (fn_name g) tag]) pc l u.
Proof.
  intros call l saved roots rc ws lines site name Program Built Unique Member Plain X Block Split Skip EB ItemAt Lower Here Framed Small Image Ready Back Path State.
  pose proof Program as (V & Simple & Keep & Env).
  destruct (item_facts _ _ X) as (Caller & _ & Plan & Ctx & _). apply nth_error_In in Caller.
  assert (Ok : Validate.valid_inst md (Validate.temp_defs (fn x)) call = true).
  { apply (proj1 (forallb_forall _ _) (proj1 (proj2 (LocatedBindings.block_checks _ _ _ V Caller Block)))).
    rewrite Split. apply in_or_app. right. apply in_or_app. right. now left. }
  destruct (target _ _ _ _ _ _ _ _ _ _ _ _ V (proj1 Env) Built Unique Member Plain Ok Lower)
    as (Find & Fixed & Classes & N & first & bs & i & pl & r & Blocks & Low & Alloc & Ret & Listed & EntryItem & Label).
  destruct (Image pl r Low Alloc) as (im & Run & Params).
  pose proof (checked_inputs _ _ _ _ _ _ _ _ _ _ _ _ V Simple Keep X EB ItemAt Ok Lower) as Inputs.
  destruct (mixed_at x outer (call_machine parent) st locals cs b lead res g args rest m fuel u Program X Ready Path State Skip Inputs) as (xs & zs & Given).
  fold l roots rc in Given. destruct (P.same_packet parent _ n _ _ _ _ _ _ _ Given Classes) as [Packet Lanes].
  exists xs,zs,first,bs,i,pl,r,im. split; [exact Given|]. split; [exact Blocks|]. split; [exact Low|].
  split; [exact Alloc|]. split; [exact Ret|]. split; [exact Listed|]. split; [exact Run|]. split; [exact Packet|].
  split; [exact EntryItem|]. split; [exact Label|].
  destruct (resume a _ _ _ _ _ _ _ _ _ Here) as [Bound Return].
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (here _ _ _ _ _ _ _ _ State) as (p & q & F & C & Body).
  cbn [l at_inst lc_frame lf_fn lf_store] in F,C,Body. assert (p = lowered x) by congruence. subst p.
  assert (q = context x) by congruence. subst q.
  pose proof (SelectInv.area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  eapply (P.progress a parent lo l ge _ w md outer cs u ls rc n _ _ args xs zs pc (fn_name g) tag _
    Ready Back Chain (body_frame _ _ _ _ _ Body) Area Framed Given N Small Label Bound).
  intros v child Passed Decode Step PC Arrive.
  set (inner := mkFunctionCall name g xs m child).
  assert (Pair : forall env, initial env = taken child -> paired env (fun loc cap => exists lw, incoming env loc = Some lw /\ roots lw cap)
      (B.actual g n) (bindings g xs)).
  { intros env Init. eapply bind_packet; [exact Given|exact Classes|]. rewrite <- Lanes. now apply Arrive. }
  set (next := entry_state g (B.initial_store rt inner n pl r im) first ((saved,mkPending res None)::cs) m fuel).
  enough (CallStep : lstep ge lo (at_inst (fn x) st locals cs (b_label b) (call::rest) (b_jump b) m fuel) next).
  { exists next. split.
    - eapply rt_trans; [exact (local_run _ _ _ _ _ (local_locations ge lo [] (fn x) st locals cs (b_label b) lead (call::rest) (b_jump b) m fuel Skip))|now apply rt_step].
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact CallStep|]. split; [now rewrite PC|]. split; [now exists v|exact Pair]. }
  unfold next. eapply SelectCall.suspend with (g:=g) (xs:=xs)
    (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None (Enter (b_label first) None));
    [exact (mixed_values _ _ _ _ _ _ _ _ _ Given)|exact Find| |].
  - apply (packet_frame_at _ _ bs _); try assumption. apply (f_equal (@List.length class)) in Classes. rewrite !length_map in Classes.
    now rewrite (proj1 (mixed_size _ _ _ _ _ _ _ _ Given)),Classes.
  - change (loaded (function_placement (module_symbols md) g) (bindings g xs) (B.initial_store rt inner n pl r im)).
    unfold function_placement. rewrite Low,Alloc.
    exact (seed_loaded rt (SelectSavedBuffer.view inner) im (allocated_placement g pl r) _ _ (B.bank inner (fun _ => false))
      (bounds (from_plan pl (rc_cx r))) eq_refl _ (Pair (B.bank inner (fun _ => false)) eq_refl) Params).
Qed.
End Call.
