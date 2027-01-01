(** A checked opaque pointer has the same address in both halves of
    its machine pair. The guard saves that address before it reads the
    signature. A mismatch carries the saved word to the generic label. *)
From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Text Plan Layout EmitInst Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64AuditDecode Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64StaticUsesLines Amd64AuditCompiler
  Amd64LoopGuard Amd64File Amd64Checks Amd64Labels Amd64Compiled Amd64IR Located LocatedAllocation Gimso
  SelectRep SelectFile SelectFragment SelectMoves SelectReturn SelectALU SelectSpill SelectFootprint
  SelectFastGuard SelectFastSetup SelectFastWindow SelectAccessStep SelectDriver SelectInv SelectFlow
  SelectLiveness SelectAuxSlot SelectCall SelectRouting SelectTerms SelectImportLane SelectCompare ServiceRequest.
From Backend Require SelectRuntime SelectRetained SelectFamilies SelectLocalState SelectWindows SelectRoutes
  SelectDynamicWindow SelectDynamicForm OpaqueService OpaqueRoute OpaqueMachine LocatedTyped SelectTyped SelectFastForm SelectDirect
  SelectMapKeep SelectIndirectSetup SelectCrossEdge OpaqueLoader OpaqueSite.
From Backend Require ServiceSetup.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The loader checks the initial tag. The runtime keeps that tag
    readable after the caller writes its private stack slot. *)
Lemma live_tag {count} (files:Fin.t count -> SelectCrossEdge.file) locate i initial expected w ge q sig :
  let a := SelectCrossEdge.addr (files i) in let b := base q in
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true ->
  OpaqueSite.runtime a w initial -> In b (ge_opaque ge) -> SelectRuntime.outside_function w b ->
  Abi.call_signature (dest q) (args q) = Some sig -> forall v m, SelectRuntime.represents_memory w v m ->
  OpaqueRoute.tagged v b (read_at S64 (bytes initial) (b+16)).
Proof.
  intros a b Check Runtime Member Outside Sig v m Memory.
  destruct (OpaqueLoader.sound files locate i initial expected _ _ _ _ _ Check Member Sig)
    as (tag & key & Tag & _ & Entry & _).
  rewrite (proj2 Tag). exact (proj1 (Runtime b Outside v m Memory tag sig key Tag Entry)).
Qed.

Lemma jump {rt lines} (a:addresses rt lines) h pc u generic dst tag sig :
  flags u ZF = (tag =? sig) -> label_pc lines generic = Some dst ->
  file_step a h pc (ins0 "jne" [sym generic]) u = Some (Go (if tag =? sig then S pc else dst),u).
Proof.
  intros Flags Label. change (option_map (fun j => (Go j,u)) (resume_pc lines (S pc)
    (if negb (flags u ZF) then Some generic else None)) = Some (Go (if tag =? sig then S pc else dst),u)).
  rewrite Flags. destruct (tag =? sig); [reflexivity|]. cbn [negb resume_pc]. now rewrite Label.
Qed.

Section Run.
Context {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect}
  (own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
  {rt lines} (a:addresses rt lines) (route:routing a) (ge:genv) (lo:layout) (cut:nat -> bool)
  (after:function_call -> lconfig -> nat -> machine -> Prop) (c:function_call).
Let run := run_by route (OutsideStep:=OutsideStep) own result ge lo cut after c false.

Lemma compare l next u b sig tag generic dst pc :
  (forall v p n r, reaches route c (S pc) v -> OpaqueMachine.tag_access b p n r -> own c (lc_mem l) v p n r) ->
  16 <= b < 2^48 -> get_reg S64 RCX u = b -> OpaqueRoute.tagged u b tag ->
  0 <= sig < size_modulus S64 -> tag <> sig -> label_pc lines generic = Some dst ->
  placed_at lines pc (compare_lines sig generic) -> cut (S pc) = false -> cut (S (S pc)) = false ->
  cut dst = false -> reaches route c pc u -> lreachable ge lo l next ->
  (forall z, reaches route c dst z -> unchanged u z RAX -> run next dst z) -> run l pc u.
Proof.
  intros Grant Range C [Map Word] Fits Miss Label Here Open More End Reach Steps Exit.
  pose proof (OpaqueMachine.signature_flags a c lo l (fun _ _ _ => OpaqueMachine.tag_access b)
    u b sig tag (fun _ _ _ _ H => H) Range C Map Word Fits) as Test.
  cbn [compare_lines signature_test app] in Here.
  destruct (SelectRoutes.placed_cons _ _ _ _ Here) as [Move Tail].
  destruct (SelectRoutes.placed_cons _ _ _ _ Tail) as [Cmp Last].
  destruct (SelectRoutes.placed_cons _ _ _ _ Last) as [Jne _].
  unfold run. eapply routed_line; [exact Move|apply ordinary_here; discriminate| |].
  { assert (Wide : wide_immediate_fits sig = true).
    { unfold wide_immediate_fits. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt.
      change (-9223372036854775808 <= sig < size_modulus S64). lia. }
    exists (Basic (Ordinary (IMov S64 (SImm sig) RSI))). split.
    - lazy -[wide_immediate_fits]. now rewrite Wide.
    - intros p n r T. rewrite file_attempted_basic in T. discriminate. }
  intro h. destruct (Test h pc) as (v & _ & Go1 & Safe & Test2). unfold ins in Go1. rewrite Go1. exists l. split; [apply rt_refl|]. rewrite Open.
  assert (At : reaches route c (S pc) v) by (eapply reach_step; [exact Reach|exact Move|apply ordinary_here; discriminate|exact Go1]).
  eapply routed_line; [exact Cmp|apply ordinary_here; discriminate| |].
  { destruct Safe as (o & D & P). exists o. split; [exact D|]. intros p n r T.
    destruct (P p n r T) as [Read|Other]; [left; now apply Grant|now right]. }
  intro h'. destruct (Test2 h' (S pc)) as (z & Go2 & Flags & Same). unfold ins in Go2. rewrite Go2. exists l. split; [apply rt_refl|]. rewrite More.
  assert (To : reaches route c (S (S pc)) z) by (eapply reach_step; [exact At|exact Cmp|apply ordinary_here; discriminate|exact Go2]).
  eapply routed_line; [exact Jne|apply ordinary_here; discriminate| |].
  - exists (Basic (Jump (Some CondNE) generic)). split; [reflexivity|]. intros p n r T. rewrite file_attempted_basic in T. discriminate.
  - intro h''. pose proof (jump a h'' (S (S pc)) z generic dst tag sig Flags Label) as Go3.
    apply Z.eqb_neq in Miss. rewrite Miss in Go3. unfold ins0 in Go3. rewrite Go3. exists next. split; [exact Steps|]. rewrite End.
    apply Exit; [|exact Same]. eapply reach_step; [exact To|exact Jne|apply ordinary_here; discriminate|exact Go3].
Qed.
End Run.

Definition checked_store (st : store) q := fun h =>
  if home_dec h (HGhost (operand q) false) then CWord (WPtr (OpaqueService.pointer (base q))) else st h.

Lemma bind ge lo f st locals m fuel q p :
  let pm := lo_place lo f in let ptr := WPtr (OpaqueService.pointer (base q)) in
  let l := cursor f st locals [] (label q) (Let (operand q) F CheckFunction [Tmp p] :: code q :: rest q) (branch q) m fuel in
  In (operand q,F) (pm_temps pm) -> (forall k, In (operand q,k) (function_temps f) -> k = F) ->
  pm_temps pm = function_temps f -> pm_home pm (operand q) = HGhost (operand q) false ->
  lookup p (view pm st) = Some ptr -> In (base q) (ge_opaque ge) ->
  let last := checked_store st q in let next := cursor f last locals [] (label q) (code q :: rest q) (branch q) m fuel in
    local_path ge lo [] l next /\ only_ghosts st last /\ at_lower ge (config_of lo next) q.
Proof.
  intros pm ptr l Member Unique Temps Ghost Input Registered.
  assert (Checked : function_check_res ge (OpaqueService.pointer (base q)) = Some ok)
    by (apply OpaqueService.check_exact; now split).
  set (last := checked_store st q).
  assert (Other : forall h, h <> HGhost (operand q) false -> last h = st h).
  { intros h Ne. unfold last,checked_store. destruct (home_dec _ _); congruence. }
  assert (Cell : last (HGhost (operand q) false) = CWord ptr).
  { unfold last,checked_store,ptr. destruct (home_dec _ _); congruence. }
  assert (Read : read_temp pm last (operand q) F = Some ptr) by (unfold read_temp; now rewrite Ghost,Cell).
  split.
  - apply rt_step. split.
    + eapply lstep_local with (s0:=st) (s1:=st) (s2:=last)
        (c':=at_code (config_of lo l) (label q) (code q::rest q) (branch q) (put (operand q) ptr (view pm st)) m);
        try apply loses_same; try reflexivity.
      * apply step_next. unfold l. cbn -[view lookup function_check_res]. fold pm. rewrite Input.
        unfold ptr. cbn -[view function_check_res OpaqueService.pointer]. now rewrite Checked.
      * change (writes pm [operand q] (view pm st) (put (operand q) ptr (view pm st)) st last). split.
        -- intros d k InT Write. rewrite lookup_put_name in *. destruct (name_eqb d (operand q)) eqn:Eq.
           ++ apply name_eqb_true in Eq. subst d. rewrite Temps in InT. now rewrite (Unique k InT).
           ++ apply name_eqb_false in Eq. destruct Write as [[Bad|[]]|Changed]; congruence.
        -- intros h Free. apply Other. intros ->. apply (Free (operand q) F Member (or_introl (or_introl eq_refl))). now left.
    + split; [reflexivity|]. split; [reflexivity|]. intros d Class [<-|[]]. discriminate (Unique P Class).
  - split.
    + split; [|split; intros; apply Other; discriminate]. intros h c H _.
      destruct (home_dec h (HGhost (operand q) false)) as [->|Ne]; [congruence|]. exists h. now rewrite Other in H.
    + assert (Q : lookup (operand q) (view pm last) = Some ptr).
      { apply LocatedLive.view_read; [exact (in_map fst _ _ Member)|]. intros k InT. rewrite Temps in InT. now rewrite (Unique k InT). }
      split; [reflexivity|]. split; [reflexivity|]. split; [|exact Checked].
      change (value_x ge (view pm last) F (Tmp (operand q)) = Some ptr). unfold value_x. now rewrite Q.
Qed.

(** The machine path stops at the first instruction of the generic
    sender. The local IR path has only bound the checked pointer. *)
Theorem generic_body {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect}
    (own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
    (More : forall f m v p n r, FileCall.owned f m v p n r -> own f m v p n r)
    w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c st locals m fuel q u
    x ord eb off op idx dst p sig size cells need results tag after :
  let f := fn x in let rc := context x in let s := call_machine c in let lo := layout_of md in
  let check := Let (operand q) F CheckFunction [Tmp p] in let raw := code q :: rest q in
  let l := cursor f st locals [] (label q) (check :: raw) (branch q) m fuel in
  let run := run_by route (OutsideStep:=OutsideStep) own result ge lo (cuts os md) after c false in
  let pc := start os x in let lab := local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic" in
  program_ok md ge -> SelectRuntime.honest w rt -> SelectRuntime.ready w md c ->
  LocatedTyped.located_operands lo l -> body_history md l ->
  active_frame w md os a c s l u -> backed c u -> SelectRetained.resident w md c l u ->
  SelectLocalState.live w md c l u -> reaches route c pc u ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) pc (emitted x) ->
  (forall block, nth_error (fn_blocks f) ord = Some block -> SelectDirect.call_suffix block eb off = check :: raw) ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer (base q))) -> In (base q) (ge_opaque ge) ->
  tag <> sig ->
  (Abi.call_signature (dest q) (args q) = Some sig -> sig <> Abi.never_signature ->
    forall v addr n r, reaches route c (S (pc + List.length (guard_lines rc p))) v ->
      OpaqueMachine.tag_access (base q) addr n r -> own c m v addr n r) ->
  (SelectRuntime.outside_function w (base q) -> Abi.call_signature (dest q) (args q) = Some sig ->
    forall v, SelectRuntime.represents_memory w v m -> OpaqueRoute.tagged v (base q) tag) ->
  (forall first z, let next := cursor f (checked_store st q) locals [] (label q) raw (branch q) m fuel in
    local_path ge lo [] l next -> at_lower ge (config_of lo next) q -> label_pc (output_lines os) lab = Some first ->
    reaches route c first z -> active_frame w md os a c s next z -> backed c z -> SelectRetained.resident w md c next z ->
    SelectLocalState.live w md c next z -> (forall d, slot (rc_cx rc) KAux = Some d -> contents s z d = base q) ->
    SelectRuntime.outside_function w (base q) -> function_header z (base q) -> OpaqueRoute.tagged z (base q) tag -> run next first z) ->
  run l pc u.
Proof.
  intros f rc s lo check raw l run pc lab (V & Plain & Reads & Env) Honest Ready Typed Path State Back Roots Alive Reach Built Unique
    X Act Dec Ok Res Placed Source Input Registered Miss Grant Tags Exit.
  pose proof (proj1 (OpaqueRoute.emitted _ _ _ _ _ _ _ _ _ _ _ _ _ _ Act Dec)) as Fast.
  unfold SelectFamilies.fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec in Ok.
  destruct (nth_error _ _) as [block|] eqn:B; [|discriminate]. apply andb_true_iff in Ok as [_ Ok].
  destruct (slot _ _) as [d|] eqn:Slot; [|discriminate]. destruct (Abi.call_signature _ _) as [actual|] eqn:Sig; [|discriminate].
  rewrite !andb_true_iff,!Z.eqb_eq,Z.leb_le,Z.ltb_lt in Ok.
  destruct Ok as [[[[[[[[[[[[[[Framed Depth] Dest] Packet] Ptr] Aux] Src] Eq] Low] High] Dispatch] Emitted] Free] Single] Paths].
  subst actual. fold rc in Sig,Slot,Aux. rewrite <- Res in Sig.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Src) as (name & rest' & At & Ghost & MemberQ & _).
  rewrite (Source block eq_refl) in At. injection At as Name _ _. subst name.
  destruct (SelectWindows.item_facts md x X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
  assert (Pm : lo_place lo f = SelectFamilies.placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = SelectFamilies.placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Pm in MemberQ,Ghost,Aux. assert (Temps : pm_temps (lo_place lo f) = function_temps f) by now rewrite Pm.
  destruct (bind ge lo f st locals m fuel q p MemberQ
    ltac:(rewrite Temps in MemberQ; intros k InK; exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) InK MemberQ))
    Temps Ghost Input Registered) as (Steps & Only & Lower).
  set (last := checked_store st q) in *.
  set (next := cursor f last locals [] (label q) raw (branch q) m fuel) in *.
  destruct (SelectFamilies.pair_at w md false false x s st locals [] (label q) (check::raw) (branch q) m fuel u (Tmp p)
    X Ptr (here _ _ _ _ _ _ _ _ State) Typed ltac:(intros n E; injection E as <-; now left))
    as (addr & lw & cap & Pair & Value & _ & Root).
  assert (Small : wrap S64 addr = addr).
  { destruct Pair as [Addr _]. destruct (nm_find _ _) in Addr.
    - rewrite Addr. apply wrap_wrap.
    - destruct Addr as (e & _ & _ & ->). apply wrap_small,read_at_range. }
  specialize (Value ge). unfold value_x in Value. unfold lo,f in Input. rewrite Input,Small in Value. injection Value as <- <-.
  pose proof Roots as (K & ro & arrays & Heap & _ & [Active _] & _).
  specialize (Root K ro Active).
  assert (Pin : lw = base q /\ SelectRuntime.outside_function w (base q) /\ function_header u (base q)).
  { destruct Root as [[[_ [Bad|(i & Bad & _)]]|(i & obj & _ & _ & _ & Bad & _)]|[(n & Bad & _)|[(b & Eq & Good)|(k & i & Bad & _)]]];
      try discriminate; try (destruct (ro i); discriminate). injection Eq as <-. exact Good. }
  destruct Pin as [-> [Outside Header]].
  destruct (here _ _ _ _ _ _ _ _ State) as (pl & ctx & P & C & Body).
  change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some ctx) in C. rewrite Ctx in C. injection C as <-.
  pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
  pose proof (proj1 (aux_slot_ok _ _ _ _ _ Aux Area)) as Safe.
  assert (Current : guard_operand lo l (base q) (OpaqueFn (base q))) by (intro; exists p,(base q); now split).
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (OpaqueMachine.guard a c lo l rc u p (base q) d Area (proj1 Frame) Pair Header Current Slot Safe) as Guard.
  destruct (SelectMemoryALU.same_lines _ _) as [Slow|]; [|discriminate].
  destruct (SelectDynamicWindow.slow_window os md x _ _ (eb_label eb) idx (args q) dst Built Unique X Slow Free Placed)
    as (Label & _ & _ & _ & End & Open).
  destruct (resume_points os md x _ _ _ Slow Single) as [_ Returns].
  rewrite Slow in Placed. destruct (SelectRoutes.placed_split _ _ _ _ Placed) as [Invoke _].
  destruct (SelectRoutes.placed_split _ _ _ _ Invoke) as [Prefix _].
  destruct (SelectRoutes.placed_split _ _ _ _ Prefix) as [Here Compare].
  set (j := (pc + List.length (guard_lines rc p))%nat).
  clear H.
  assert (Inside : forall k, (pc < k <= S (S j))%nat -> cuts os md k = false).
  { intros k H. destruct (cuts os md k) eqn:Cut; [|reflexivity].
    apply existsb_exists in Cut as (y & Y & Cut). apply existsb_exists in Cut as (i & AtY & Eq).
    apply Nat.eqb_eq in Eq. subst i.
    assert (InY : (start os y <= k <= SelectWindows.finish os y)%nat).
    { destruct AtY as [<-|R]; [unfold SelectWindows.finish; lia|pose proof (SelectWindows.resume_bound os md y _ R); lia]. }
    assert (Bound : (S (S j) < start os x + List.length (prefix rc (eb_label eb) idx p sig ++ SelectIndirectSetup.fast_send rc (Abi.fast_args (args q))))%nat).
    { unfold j,pc,prefix. rewrite !length_app. cbn [compare_lines signature_test app List.length]. lia. }
    fold rc in Returns. unfold pc in H. destruct (SelectWindows.file_apart os md x y Built X Y) as [<-|Apart].
    - destruct AtY as [Eq|R]; [lia|]. specialize (Returns k R). lia.
    - unfold SelectWindows.finish in Apart,InY. rewrite Slow,length_app in Apart. fold rc in Apart. lia. }
  refine (ServiceSetup.follow (result:=result) (OutsideStep:=OutsideStep) own More a route ge lo (cuts os md) after c l
    pc u _ j _ _ Here eq_refl ltac:(intros k H; apply Inside; lia) Reach Guard _).
  - intros line Hit t. unfold guard_lines,rflight_load in Hit. repeat rewrite in_app_iff in Hit.
    destruct Hit as [[Load|LowLoad]|[Test|Store]].
    + unfold rload,with_slot in Load. destruct (nm_find p (rc_reg (context x))); [|destruct (slot (rc_cx (context x)) (KTmp p))];
        destruct Load as [<-|[]]; apply ordinary_here; discriminate.
    + unfold rlower_load,lower_load,slot_load,with_slot in LowLoad. destruct (slot (rc_cx (context x)) (KLower (KTmp p)));
        destruct LowLoad as [<-|[]]; apply ordinary_here; discriminate.
    + repeat destruct Test as [<-|Test]; try contradiction; apply ordinary_here; discriminate.
    + unfold slot_store,with_slot in Store. unfold rc in Slot. rewrite Slot in Store. destruct Store as [<-|[]]. apply ordinary_here; discriminate.
  - intros t To (v & Same & Reg & ->).
    destruct (saved_guard_body w md os a ge c s l next u v (lowered x) rc d (base q) V Plain Reads Env Ready Path State Back Roots Steps
      eq_refl eq_refl eq_refl eq_refl ltac:(intros; discriminate) ltac:(intros; discriminate) Only Plan Ctx Body Aux Same
      (SelectRuntime.linked_origins _ _ Honest) Slot Alive eq_refl) as (AtNext & Back' & Live & Cells & Word).
    set (t := set_bytes (write_at S64 (bytes v) (at_slot s d) (base q)) v) in *.
    pose proof Live as (K' & ro' & arrays' & Heap' & _).
    pose proof (Tags Outside Sig t (SelectRetained.history_at _ _ _ _ _ _ _ _ Heap')) as Tag.
    refine (compare (result:=result) (OutsideStep:=OutsideStep) own a route ge lo (cuts os md) after c l next t (base q) sig tag lab _ j
      (Grant Sig Fast) (proj1 Header) Reg Tag (conj Low High) Miss Label Compare _ _ _ To (local_run _ _ _ _ _ Steps) _).
    + apply Inside. unfold j. lia.
    + apply Inside. unfold j. lia.
    + apply Open. rewrite End. lia.
    + intros z Arrive Keep. pose proof Keep as (Bytes & Map & Regs).
      assert (Meta : SelectRuntime.metadata_kept w u z).
      { intros r H. pose proof (proj2 (proj2 (proj2 (SelectRuntime.initial_origins _ _ _ Ready)) r H)) as Away.
        rewrite Bytes,Map. unfold t. cbn [bytes mapped set_bytes]. rewrite (proj1 Same),(proj1 (proj2 Same)). split; [|reflexivity].
        apply (private_slot _ _ _ _ (base q) Safe Frame). unfold reserved in Away. unfold s in *. lia. }
      apply (Exit _ z Steps Lower Label Arrive).
      * eapply keep_frame_local; [exact Ready|exact AtNext| |reflexivity|exact Map|reflexivity|intros r _; now rewrite Bytes].
        destruct (here _ _ _ _ _ _ _ _ AtNext) as (plan & ctx & L & A & H). exists plan,ctx. split; [exact L|].
        split; [exact A|exact (preserve_body _ _ _ _ _ _ Keep H)].
      * unfold backed. now rewrite Map.
      * eapply register_roots; [exact Ready|exact Live|intros; discriminate|exact Bytes|exact Map|].
        apply Regs; [now left|discriminate].
      * unfold SelectLocalState.live,SelectLocalState.uninstalled_at,SelectLocalState.installed_at. cbn zeta.
        rewrite Bytes,(Regs RBP ltac:(now left) ltac:(discriminate)). exact Cells.
      * intros e E. injection E as <-. unfold contents in Word |- *. rewrite Bytes,Word.
        apply wrap_small. pose proof (proj1 Header). change (0 <= base q < 2^64). lia.
      * exact Outside.
      * exact (proj2 (SelectMapKeep.keep_opaque _ _ _ _ Meta (conj Outside Header))).
      * unfold OpaqueRoute.tagged,accessible in *. now rewrite Bytes,Map.
Qed.

(** Before the first service call, the ordinary path supplies both the
    operand types and the history of the live names. *)
Theorem generic {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect}
    (own : function_call -> Memory.mem -> machine -> Z -> Z -> rights -> Prop)
    (More : forall f m v p n r, FileCall.owned f m v p n r -> own f m v p n r)
    w md os {rt} (a : addresses rt (output_lines os)) ge (route:routing a) c st locals m fuel q u
    x ord eb off op idx dst p sig size cells need results tag after :
  let f := fn x in let rc := context x in let s := call_machine c in let lo := layout_of md in
  let check := Let (operand q) F CheckFunction [Tmp p] in let raw := code q :: rest q in
  let l := cursor f st locals [] (label q) (check :: raw) (branch q) m fuel in
  let run := run_by route (OutsideStep:=OutsideStep) own result ge lo (cuts os md) after c false in
  let pc := start os x in let lab := local_label (rc_cx rc) (eb_label eb) (decimal idx) "generic" in
  program_ok md ge -> SelectRuntime.honest w rt -> SelectRuntime.ready w md c -> reached md ge c l ->
  active_frame w md os a c s l u -> backed c u -> SelectRetained.resident w md c l u ->
  SelectLocalState.live w md c l u -> reaches route c pc u ->
  force_pieces (module_code_allocated md) = Some os -> unique_labels (output_lines os) = true ->
  In x (items md) -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,args q,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true -> dest q = binding_of rc dst ->
  placed_at (output_lines os) pc (emitted x) ->
  (forall block, nth_error (fn_blocks f) ord = Some block -> SelectDirect.call_suffix block eb off = check :: raw) ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer (base q))) -> In (base q) (ge_opaque ge) ->
  tag <> sig ->
  (Abi.call_signature (dest q) (args q) = Some sig -> sig <> Abi.never_signature ->
    forall v addr n r, reaches route c (S (pc + List.length (guard_lines rc p))) v ->
      OpaqueMachine.tag_access (base q) addr n r -> own c m v addr n r) ->
  (SelectRuntime.outside_function w (base q) -> Abi.call_signature (dest q) (args q) = Some sig ->
    forall v, SelectRuntime.represents_memory w v m -> OpaqueRoute.tagged v (base q) tag) ->
  (forall first z, let next := cursor f (checked_store st q) locals [] (label q) raw (branch q) m fuel in
    local_path ge lo [] l next -> at_lower ge (config_of lo next) q -> label_pc (output_lines os) lab = Some first ->
    reaches route c first z -> active_frame w md os a c s next z -> backed c z -> SelectRetained.resident w md c next z ->
    SelectLocalState.live w md c next z -> (forall d, slot (rc_cx rc) KAux = Some d -> contents s z d = base q) ->
    SelectRuntime.outside_function w (base q) -> function_header z (base q) -> OpaqueRoute.tagged z (base q) tag -> run next first z) ->
  run l pc u.
Proof.
  intros f rc s lo check raw l run pc lab Program Honest Ready Path.
  refine (generic_body (result:=result) (OutsideStep:=OutsideStep) own More w md os a ge route c st locals m fuel q u
    x ord eb off op idx dst p sig size cells need results tag after Program Honest Ready _ _).
  - destruct Program as (V & Plain & Reads & Env). destruct Path as (n & init & first & Neg & Start & Run).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ V Plain Reads (proj1 Env)
      (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Start
      (SelectTyped.typed_call w md V ge c n init first Env Ready Neg Start) l Run).
  - destruct Program as (V & Plain & Reads & Env).
    exact (reached_body md ge c l V Plain Reads Env (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))) Path).
Qed.
