(** A caller can hold a registered function pointer without knowing a
    name for it. The instruction at the check determines the request.
    The loader identifies the helper when the signatures disagree. *)
From Stdlib Require Import List String ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance ExternalMachine.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64File
  Amd64Compiled Amd64AuditCompiler Amd64StaticUsesLines Amd64ProcedureLoop Located LocatedAllocation
  Amd64LoopGuard SelectLayout Gimso SelectTerms SelectRep SelectCall SelectDriver SelectRuntime SelectInv SelectLiveness
  SelectImport SelectImportLane SelectRouting SelectCompare SelectAccessStep ServiceRequest.
From Backend Require SelectCrossEdge SelectRun SelectFamilies SelectDynamicForm SelectDirect
  SelectFastForm SelectFastWindow SelectWindows SelectTyped LocatedTyped SelectMixed LocatedCuts
  ImagePolicy OpaqueSite OpaqueService OpaqueLoader ServiceFirst ServiceCallerCuts ServiceGuard
  ServiceSetup ServiceDispatch ServiceBranch ServiceBack PrivateHeap.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The loader checks the generic slot even when the object has no fast
    entry. The same key identifies the helper and rules out a jump to
    another file in the image. *)
Lemma generic_slot {count} (files : Fin.t count -> SelectCrossEdge.file) locate relocate i initial expected
    w ge q sig :
  let a := SelectCrossEdge.addr (files i) in
  let tag := read_at S64 (bytes initial) (base q + 16) in
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true ->
  OpaqueSite.runtime a w initial -> In (base q) (ge_opaque ge) -> tag <> sig ->
  Abi.call_signature (dest q) (args q) = Some sig ->
  exists key, expected (base q) 8 = Some key /\
    (outside_function w (base q) -> ServiceSetup.selected a w q sig tag key) /\
    ServiceDispatch.routed a (ImagePolicy.leaves files locate relocate i) key.
Proof.
  intros a tag Check Runtime Member Miss Sig.
  destruct (OpaqueLoader.sound files locate i initial expected _ _ _ _ _ Check Member Sig)
    as (t & key & Tag & Want & _).
  assert (Same : tag = t) by exact (proj2 Tag).
  unfold OpaqueRoute.offset in Want. rewrite <- Same, (proj2 (Z.eqb_neq _ _) Miss) in Want.
  exists key. split; [exact Want|]. split.
  - intro Outside. exact (ServiceFirst.loaded files locate i initial expected w ge q sig key
      Check Want Runtime Member Miss Outside Sig).
  - exact (ServiceDispatch.linked files locate relocate i initial expected _ _ _ Check Member Want).
Qed.

(** The caller has already passed any source locations at the start of
    the instruction. The frame still holds the unchecked pointer. We
    evaluate the arguments after the check writes its [[ghost-state|ghost]] home. *)
Theorem request_at extra L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a)
    c st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr :
  let lo := layout_of md in let f := fn x in let pc := start os x in
  let l := cursor f st locals [] lab body jump m fuel in
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer addr)) -> In addr (ge_opaque ge) ->
  exists tmp tail xs,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    let lower := cursor f (ServiceGuard.checked_store st q) locals [] lab (code q :: tail) jump m fuel in
    body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    (forall block, nth_error (fn_blocks f) ord = Some block -> SelectDirect.call_suffix block eb off = body) /\
    placed_at (output_lines os) pc (emitted x) /\ Abi.call_signature (dest q) argv = Some sig /\
    local_path ge lo [] l lower /\ at_lower ge (config_of lo lower) q /\ evaluated ge (config_of lo lower) q.
Proof.
  intros lo f pc l [_ Inv] Built (X & _ & Listed & Match) Head Act Dec Ok Value Registered.
  destruct (ServiceCallerCuts.outer_frame w md os a ge route c l x u lab body jump Built X Inv eq_refl eq_refl)
    as [_ State].
  destruct Inv as [Ready _ _ Path _ _ _ _ (Valid & Plain & Reads & Env) _ _].
  unfold SelectDriver.matches in Match. rewrite Act in Match. cbn [l cursor lc_frame lf_at] in Match.
  destruct Match as [[_ At]|[Resume _]].
  2: { pose proof (SelectWindows.resume_bound os md _ _ Resume) as [Bad _]. exact (False_rect _ (Nat.lt_irrefl _ Bad)). }
  pose proof (position_lines _ _ _ _ _ Listed _ _ _ (instruction_position os _ _ _ _ _ _ Act At)) as Placed.
  destruct At as (block & pre & g & post & B & _ & Align & Prefix & Pick & Point & _).
  unfold SelectFamilies.fam_dynamic_for,SelectDynamicForm.admits in Ok. rewrite Act,Dec,B in Ok.
  apply andb_true_iff in Ok as [_ Ok]. destruct (slot _ _) as [aux|]; [|discriminate].
  destruct (Abi.call_signature _ _) as [actual'|] eqn:Sig; [|discriminate].
  rewrite !andb_true_iff in Ok.
  destruct Ok as [[[[[[[[[[[[[[_ _] _] Input] _] _] Source] Eq] _] _] _] _] _] _] _].
  apply Z.eqb_eq in Eq. subst actual'.
  destruct (SelectFastForm.source_spec _ _ _ _ _ Source) as (tmp & tail & Tail & Ghost & Member & Real).
  destruct (SelectDynamicForm.decode_spec _ _ _ _ _ _ _ _ _ _ Dec) as [Form _]. subst op.
  destruct (SelectFastWindow.fast_source _ _ _ _ _ _ _ _ _ _ _ _ _ Align Prefix Pick eq_refl Real Tail)
    as (lead & Src & Skip & Rest).
  rewrite Src,<- app_assoc in Point. cbn [app] in Point. rewrite <- Rest in Point.
  injection Point as Label Body Jump. subst lab body jump.
  apply SelectDirect.no_prefix in Head; [subst lead|exact Skip].
  destruct (SelectWindows.item_facts _ _ X) as (InFile & _ & Plan & Ctx & _). apply nth_error_In in InFile.
  assert (Pm : lo_place lo f = SelectFamilies.placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = SelectFamilies.placement_of x).
    unfold function_placement. now rewrite Plan,Ctx. }
  rewrite <- Pm in Ghost,Member. assert (Temps : pm_temps (lo_place lo f) = function_temps f) by now rewrite Pm.
  set (q0 := Ask addr tmp (b_label block) (binding_of (context x) dst) argv tail (b_jump block) []).
  destruct (ServiceGuard.bind ge lo f st locals m fuel q0 p Member
    ltac:(rewrite Temps in Member; intros k Hit; exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid InFile) Hit Member))
    Temps Ghost Value Registered) as (Steps & Only & Lower).
  set (last := ServiceGuard.checked_store st q0).
  set (next := cursor f last locals [] (b_label block) (code q0 :: tail) (b_jump block) m fuel).
  destruct (carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Path Steps) as [AtCall _].
  assert (Frame : active_frame w md os a c (call_machine c) next u).
  { eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|intros loc Away; reflexivity].
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P & C & Body).
    exists pl,rc. split; [exact P|]. split; [exact C|exact (ghost_body _ _ _ _ _ _ Only Body)]. }
  assert (Typed : forall d z, ready w md d -> reached md ge d z -> LocatedTyped.located_operands lo z).
  { intros d z R (ticks & init & first & Neg & Start & Reach).
    exact (SelectTyped.open_operands md ge _ _ _ _ _ _ Valid Plain Reads (proj1 Env)
      (proj1 (proj1 (ready_at _ _ _ R))) Start (SelectTyped.typed_call w md Valid ge d ticks init first Env R Neg Start) z Reach). }
  unfold SelectFamilies.dynamic_packet in Input. rewrite !andb_true_iff in Input. destruct Input as [[_ Input] _].
  assert (Mixed : forallb (SelectFamilies.mixed_argument x) argv = true).
  { rewrite forallb_forall in Input |- *. intros [k v] Hit. specialize (Input _ Hit). destruct k; try discriminate; simpl; auto. }
  destruct (SelectFamilies.packet_at_call w md os a ge false false Typed x c (call_machine c) last locals []
    block [] (code q0) tail m fuel u argv true X Ready Frame AtCall Mixed
    ltac:(intros tmp' InT; now right) ltac:(intros; assumption)) as (xs & zs & Given).
  exists tmp,tail,xs. split; [reflexivity|]. split.
  - intros b E. unfold f in E. rewrite B in E. injection E as <-. exact Tail.
  - split; [exact Placed|]. split; [exact Sig|]. split; [exact Steps|]. split; [exact Lower|].
    exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given).
Qed.

(** The image determines which helper the caller will enter. The service
    still has to supply that helper, and the caller has to account for
    its local objects and continue after each possible reply. *)
Theorem enabled {count} (files : Fin.t count -> SelectCrossEdge.file) locate relocate i initial expected table
    extra L w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a)
    c st locals lab body jump m fuel u x ord eb off op idx dst p sig argv size cells need results addr :
  let lo := layout_of md in let f := fn x in let pc := start os x in
  let l := cursor f st locals [] lab body jump m fuel in
  files i = SelectCrossEdge.File md (output_lines os) rt a ge table ->
  (forall key, ServiceDispatch.routed a (ImagePolicy.leaves files locate relocate i) key ->
    ServiceDispatch.routed a (SelectRun.leaves (policy_of route)) key) ->
  OpaqueLoader.check files locate i initial expected (ge_opaque ge) = true -> OpaqueSite.runtime a w initial ->
  ServiceCallerCuts.cut extra L w md os a ge route [] c l pc u ->
  force_pieces (module_code_allocated md) = Some os -> SelectDriver.site os md x l pc ->
  SelectWindows.real_head body -> SelectDriver.action x = Instruction ord eb off op ->
  SelectDynamicForm.decode op = Some (idx,dst,p,sig,argv,size,cells,need,results) ->
  SelectFamilies.fam_dynamic_for true md x = true ->
  lookup p (view (lo_place lo f) st) = Some (WPtr (OpaqueService.pointer addr)) -> In addr (ge_opaque ge) ->
  read_at S64 (bytes initial) (addr + 16) <> sig ->
  exists tmp tail xs key,
    let q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs in
    let lower := cursor f (ServiceGuard.checked_store st q) locals [] lab (code q :: tail) jump m fuel in
    expected addr 8 = Some key /\ body = Let tmp F CheckFunction [Tmp p] :: code q :: tail /\
    local_path ge lo [] l lower /\ at_lower ge (config_of lo lower) q /\ evaluated ge (config_of lo lower) q /\
    forall svc b P, symbol_name b = key ->
    (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w /\
      PrivateHeap.registered extra m /\ InitialCaps.sources_ok ge xs m) ->
    ServiceBranch.supplies extra svc L w md os a ge route addr b ->
    ServiceBack.continues extra svc L w md os a ge route c lower (continuation lower q) (call_machine c)
      (SelectWindows.finish os x) P ->
    ServiceFirst.enabled extra svc L w md os a ge route c q b x eb idx p P l pc.
Proof.
  intros lo f pc l File Policy Check Runtime Cut Built Site Head Act Dec Family Value Member Miss.
  destruct (request_at extra L w md os a ge route c st locals lab body jump m fuel u x ord eb off op idx dst p sig
    argv size cells need results addr Cut Built Site Head Act Dec Family Value Member)
    as (tmp & tail & xs & Body & Suffix & Placed & Sig & Steps & Lower & Args).
  set (q := Ask addr tmp lab (binding_of (context x) dst) argv tail jump xs) in *.
  destruct (generic_slot files locate relocate i initial expected w ge q sig Check
    ltac:(rewrite File; exact Runtime) Member Miss Sig) as (key & Key & Selected & Routed).
  rewrite File in Selected,Routed. exists tmp,tail,xs,key.
  split; [exact Key|]. split; [exact Body|]. split; [exact Steps|]. split; [exact Lower|]. split; [exact Args|].
  intros svc b P Name Laws Supply Continue. subst key body.
  exists st,locals,m,fuel,ord,off,op,dst,sig,size,cells,need,results,(read_at S64 (bytes initial) (addr + 16)).
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Laws|]. split; [exact (proj1 Site)|].
  split; [exact Act|]. split; [exact Dec|]. split; [exact Family|]. split; [reflexivity|].
  split; [exact Placed|]. split; [exact Suffix|]. split; [exact Value|]. split; [exact Member|].
  split; [exact Miss|]. split; [intros Out _; exact (Selected Out)|]. split; [exact Args|].
  split; [exact (Policy _ Routed)|]. exact (conj Supply Continue).
Qed.
