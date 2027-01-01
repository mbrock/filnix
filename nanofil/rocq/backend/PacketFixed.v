(** A tag mismatch sends the arguments to the remote adapter. The caller must handle a refused packet as
    well as a returned value. *)

From Backend Require ColdRequest PointerMode Rows PointerEdge.
From Stdlib Require Import String List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require Import SelectTerms Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64AllocatedHome
  Amd64StaticUsesLines Located Gimso SelectRep SelectStack SelectDriver SelectRuntime SelectInv
  SelectRetained SelectAdapterFrame SelectAdapterCopy OpenLocated OpenReplay SelectImport
  SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectIndirectLink
  SelectIndirectFrame SelectIndirectEntry SelectImportLane SelectRouting SelectCrossEdge FunctionImage
  ImageViews FileCuts.
From Backend Require SelectGenericSend SelectSuspended SelectFreeLocated SelectMixed CallerMiss PacketGenericBack
  BufferedOrigin BufferedEvent SelectVariadicDepth Lift ExitHistory SelectRun DirectManifest NextChoice
  JointFamilies JointInvariant LibraryOffer GenericMiss PointerCut LiveReturn Amd64Compiled CallerDest
  SelectDynamicForm SendCut RemoteMiss RemoteFixedSite RemoteVariadic RemoteTransfer FixedActivation
  PointerPlan PointerShort MarkRoute PacketNamed.
From Backend Require PacketAdmit PacketProtect PacketFastBack FixedSender BufferedBase BufferedPush BufferEntry Ledger SelectProjection SelectContext.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {loader : option ColdRequest.snapshot}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let E := Rows.effect loader extra L.
Hypothesis Gates : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks root first.
Definition checks_with {snapshot : option ColdRequest.snapshot} :=
  (match snapshot with None => JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first | Some _ => False end) \/
  exists read, PointerPlan.named_only (JointFamilies.local arms) /\ FixedActivation.admission (at_file V root) (files root) first /\
    RemoteMiss.sites raw V providers locate marks read (JointFamilies.ptr arms) /\
    forall i, (exists both, RemoteFixedSite.scan raw locate V providers read both (JointFamilies.ptr arms) i = true) /\
      RemoteVariadic.stable V read i.
Definition checks := @checks_with None.
Hypothesis Checks : checks_with (snapshot:=loader).
Variable evidence : @SendCut.evidence count.
Hypothesis Reports : PointerEdge.reports (extra:=extra) (loader:=loader) raw locate relocate V providers evidence.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Context {how : BufferedOrigin.binding}.
Let pol := policy_of (PointerMode.mode (loader:=loader) (extra:=extra) raw V providers ptr locate units relocate root first evidence Linked Services i D how).
Let A := files i.
Let ge := env A.
Let md := program A.
Let lo := layout_of md.
Theorem run os (a : addresses (rt A) (output_lines os)) (route:routing a) c priv l call j base sig pc v x off
    ord eb pos op idx out p0 size cells need results
    parent u pl rc dest xs zs exc retok finish :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let k := address_of a (S pc) in let entry := push_address v k in
  let lines := copy_lines rc dest exc retok finish in
  let last := (S pc + length lines)%nat in let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  A = File md code (rt A) a ge (table A) ->
  policy_of route = pol ->
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first i D c how ->
  PointerCut.cut (extra:=extra) raw V providers i D how c l call xs ->
  (is_free_name (site_name call) = false -> PointerEdge.sent (extra:=extra) (loader:=loader) raw V providers i how c call xs (lc_mem l)) -> Ledger.account w (call_memory c) (lc_mem l) -> open_reached E md ge c l ->
  (local_objects f <> [] -> 2^47 <= fst (local_space w) /\ stable w) ->
  FixedSender.ready w md c how -> BufferedBase.anchor w md os a how c priv u ->
  program_ok md ge -> BufferedBase.setup w md c priv -> honest w (rt A) -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ BufferedBase.support w md os a route c -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a priv parent l u -> FixedSender.backed c u -> resident w md c l u -> frame_ready l ->
  SelectLocalState.live w md c l u -> In (IFunc f) md -> SelectSuspended.call_suffix resume ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  rc_framed rc = true -> SelectRep.depth rc mod 16 = 0 -> dynamic_home pm rc dest -> site_result call = binding_of rc dest ->
  SelectDriver.action x = Instruction ord eb pos op ->
  SelectDynamicForm.decode op = Some (idx,out,p0,sig,args,size,cells,need,results) ->
  site_result call = binding_of (SelectDriver.context x) out ->
  function_lower w n = Some base -> i <> j -> DirectManifest.owner providers n = Some j ->
  find_fn ge n = None -> (forall t addr, fast_object w n = Some (t,addr) -> t <> sig) ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  pc = (SelectDriver.start os x + off)%nat -> nth_error (emitted x) off = Some generic_line ->
  SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  get_reg S64 RSI v = base -> represents_memory w v (lc_mem l) ->
  mapped v = mapped u -> stack v = stack u -> tls v = tls parent ->
  (forall x, ~ cc parent x -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  (S pc < length code)%nat -> nth_error code pc = Some generic_line -> unique_labels code = true ->
  (length args <= 32)%nat -> get_reg S64 RDX v = 8 * Z.of_nat (length args) ->
  SelectGenericSend.packet_at c R v 0 (buffer_args args) xs -> placed_at code (S pc) lines ->
  (forall j, (S pc <= j < last)%nat -> cuts os md j = false) -> channel_exit md os resume (lc_callers l) last ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l pc v.
Proof.
  intros outer lf f pm args n code k entry lines last resume R Listing Policy Called Cut OriginSent Trace Actual Laws Facts Anchor Program Ready Honest Reach Replay Outside Origin
    State Back (K & ro & arrays & Heap & Homes & [Active _] & Older & Slots & Lock) Control LocalState Member Suffix Plan Ctx
    Framed Depth Home Res Act Dec BindingOk Pin Diff Owner Absent Different Built Item On Eq At
    Given Base Hist Map SP Thread Bytes BP Regs Bound Line Unique Len Size Send Here Inside Exit.
  pose proof Gates as (Good & _ & _ & Targets & _ & Scan & _ & [Pass _] & Routed & _).
  destruct (CallerDest.resolve (extra:=extra) raw locate relocate V providers marks (JointFamilies.abort arms) ptr i D os x off ord eb pos op idx out p0 sig size cells need results call v (lc_mem l) j
    ltac:(destruct Checks as [Old|(read & _ & _ & Test & Load)];
      [destruct loader; [contradiction|]; destruct Old as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & Need) & _); now left|
       right; exists read; exact (conj (Test i os x Built Item On) (conj (proj1 (Load i)) (conj (proj2 (Load i)) (Good j))))])
    Built Item On At Act Dec BindingOk Honest Hist ltac:(rewrite Base; exact Pin) Diff Owner Absent Different)
    as (Mismatch & Ordinary & Tag & Range & A16 & Access & g & key & q & (One & Link & _ & Find & Name & Check & Label & Pc) & Exclude & Foreign & Word).
  rewrite Base in Mismatch,Range,A16,Access,Word. rewrite <- Eq in One.
  set (b := Binding key g (env (files j))).
  pose proof (proj1 (proj2 Cut)) as Site.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  destruct (PacketProtect.protect w md os a ge c priv l call b pl rc parent u ls K ro arrays v k key xs false Program Ready (BufferedBase.prior _ _ _ _ Ready) Honest Reach
    (SelectFreeLocated.invocation _ _ _ _ Site) State LocalState Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    ltac:(unfold stack_slack; cbn; lia) eq_refl Map ltac:(now rewrite Z.add_0_r) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Clear & Links & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Frames & Preserved & Strict & Past & Rows & Pages & Live).
  fold entry in Saved,Child,Pos,Align,Low,Back',Prior,Clear,Context,Reg,Typed,Meta,Away,Live.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  set (J := SelectCrossMap.live w K entry (lc_mem l)) in Live.
  assert (Packet : SelectMixed.mixed rc parent u (view pm (lf_store lf)) (home_lower w J (lc_mem l) ro u) args xs zs).
  { clear -Given Live. induction Given; [constructor|now apply SelectMixed.scalar|]. apply SelectMixed.pointer; auto. }
  pose proof (SelectIndirectEntry.relocate _ _ _ _ _ _ _ R (fun lw cap H => H J ro Live) _ _ _ Send) as Sent.
  destruct (PacketAdmit.admit_indirect w md ge a c priv l call b pc (frame_link rc parent::ls) K ro arrays v key xs thread _
    rc parent u _ zs false Program Facts Ready Reach Replay Bound Line (ex_intro _ xs Packet) (conj Len (conj Size Sent)) Child Low Align Back' Prior Clear Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [(Cont & _ & Valid & Source & _ & Enter) Registered].
  assert (Nonnegative : 0 <= stack entry) by (apply (proj1 (get_reg_range S64 RSP entry))).
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Less. fold outer in Less.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold outer in High,Low.
  change (stack entry + 8 + 0 = stack u) in Pos.
  assert (Both : accessible S64 (stack v-8) v = true /\ limit v <= stack entry - 24 + SelectVariadicDepth.promotion_depth args).
  { assert (Same : limit v = limit parent).
    { unfold limit at 1. rewrite Thread, <- (SelectInv.current_limit _ _ _ _ _ _ _ _ State).
      apply read_at_agree. intros h J0. apply Bytes. unfold cc,cc_at. change (0 <= h < 8) in J0. lia. }
    destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some z) in A0. rewrite Ctx in A0. injection A0 as <-.
    destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
      (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (_ & Floor & _ & Push & _).
    split; [unfold accessible; now rewrite Map,SP|].
    destruct (SelectVariadicDepth.mixed_depth args Len) as (Out & Alloc & _). unfold SelectVariadicDepth.promotion_depth. lia. }
  destruct Both as [Page Space].
  destruct (PointerCut.reached_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut)
    as (cfg & Path & Invoke & Values & Mem & Raw).
  set (inner := mkFunctionCall key g xs (lc_mem l) entry).
  set (links := frame_link rc parent :: ls).
  set (F := SelectContext.Context outer (BufferedOrigin.lent c) k links (SelectProjection.local_projection md (waiting_calls l call) links (lc_mem l) outer entry) K ro arrays (args_of (callee b))).
  set (childD := snapshot md (waiting_calls l call) links c inner (registered_frame w) (reserved entry) K).
  assert (Ask : GenericMiss.generic_entry_roots files locate relocate V L extra i pc v j q D c how childD inner call cfg F).
  { unfold GenericMiss.generic_entry_roots. cbn zeta. fold A. rewrite Listing at 1.
    split; [exact Line|]. split; [exact Exclude|]. split; [exact Foreign|].
    split; [unfold pushable; fold A; rewrite Listing; split; [exact Bound|split; [lia|exact Page]]|].
    split; [exact One|]. exists xs,g,key,sig,thread. cbn zeta. rewrite Mem,Base.
    refine (conj Path (conj Invoke (conj Ordinary (conj Raw (conj Values (conj Pin (conj Hist (conj Tag
      (conj (or_intror (conj A16 Mismatch)) (conj Range (conj Access (conj Word (conj Link (conj Find (conj Name (conj Check (conj Label (conj Pc _)))))))))))))))))).
    assert (Kpc : address_of (addr A) (S pc) = k) by (rewrite Listing; reflexivity).
    rewrite Kpc. exact (conj eq_refl (conj Cont (conj Valid (conj Source (conj Enter (conj Registered Space)))))). }
  apply as_tree. rewrite Policy.
  pose proof (PointerCut.live_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut) as LiveCut.
  refine (CallerMiss.transfer_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D _ c evidence Good Targets
    (MarkRoute.predecessor raw locate units relocate V providers library provide marks (JointFamilies.dyn arms) (JointFamilies.local arms) Routed Pass Scan Good)
    (PacketNamed.reserve_with raw locate units relocate V providers library provide marks root first Gates)
    (BufferedBase.checked E w ge) _ _ BufferEntry.owned
    _ k os x off l pc v j q childD inner call cfg F Reports (OriginSent Ordinary) Listing eq_refl Called (or_intror eq_refl) _ Built Item On Eq At LiveCut eq_refl Ask _ _).
  - pose proof Saved as (_ & _ & [Above _] & _). fold outer. lia.
  - destruct Checks as [Old|(read & Local & Initial & Test & Load)].
    + destruct loader; [contradiction|]. exact (PointerShort.path raw locate units relocate V providers library provide marks root first Old Linked Services
        _ _ _ _ _ _ _ _ _ _ _ _ _ Ask Called).
    + exact (RemoteTransfer.stop_with (loader:=loader) raw locate units relocate V providers root first Linked Services Good Initial i D c how
        pc v j q childD inner call cfg F Called Ask (RemoteMiss.checked raw V providers locate marks read units relocate library provide ptr
          (JointFamilies.local arms) Local Pass Test _ _ _ _ _ _ _ _ _ _ _ _ _ Good (proj2 (Load i)) Honest Ask)).
  - intros t o m _ Delivery Paid _. exists l. split; [apply rt_refl|].
    destruct (LiveCut Ordinary) as (_ & _ & Waiting).
    destruct (LiveReturn.resume raw V providers i D c l call xs o m Waiting Paid) as [Reserve Keep].
    change (SelectRun.tree a E pol BufferEntry.owned (BufferedBase.checked E w ge) ge lo c (cuts os md)
      (BufferedBase.either w md os a how E ge route c) (cuts os md (S pc)) l (S pc) t).
    rewrite <- Policy. apply as_tree.
    exact (PacketGenericBack.back E w md os a ge route c priv l call b xs o m parent u pl rc ls K ro arrays k entry key t dest (S pc) exc retok finish (env (files j))
      Facts Anchor Links Preserved Program Ready Honest Reach Replay Outside Origin Control Reserve Trace Actual Laws Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames
      Site LocalState Args Ordinary Keep Context Delivery Unique Here Inside Exit).
Qed.
End Run.
