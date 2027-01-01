(** The fast entry receives the arguments when the signature matches. Its return must restore the caller
    even when the caller still needs to install a pointer result. *)

From Backend Require ColdRequest PointerMode Rows PointerEdge.
From Stdlib Require Import String Bool List ZArith Lia Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics ExternalMachine.
From Backend Require PointerRuntime.
From Backend Require Import SelectTerms Layout Regs Amd64Word Amd64Machine Amd64Step Amd64ProcedureLoop
  Amd64File Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located Gimso SelectRep SelectStack
  SelectDriver SelectRuntime SelectInv SelectRetained OpenLocated OpenReplay SelectImport
  SelectImportResult SelectImportRoots SelectImportEntry SelectStubRoots SelectIndirectFrame
  SelectIndirectEntry SelectImportLane SelectRouting SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require SelectSuspended SelectFreeLocated SelectMixed CallerHit CallerRestore PointerClass Hit
  SelectReservation Sites FastEvent SelectMixedWire SelectIndirectWords SelectRelease SelectIndirectRun
  ImageExtended BufferedOrigin BufferedEvent Lift ExitHistory SelectRun DirectManifest NextChoice
  JointFamilies JointInvariant LibraryOffer PointerCut LiveReturn Amd64Compiled SelectDynamicForm.
From Backend Require PacketAdmit PacketProtect PacketFastBack FixedSender BufferedBase BufferedPush BufferEntry Ledger SelectProjection SelectContext.
From Backend Require BufferedScan.
From Backend Require SendCut RemoteSite ImageEnvironment Indirect.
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
Hypothesis Runtime : PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers root first.
Variable evidence : @SendCut.evidence count.
Hypothesis OrdinaryExit : SendCut.ordinary_by raw V providers E evidence.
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
    parent u pl rc dest xs zs q b :
  let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in
  let code := output_lines os in let k := address_of a (S pc) in let entry := push_address v k in
  let resume := resume_frame_at call lf (lf_store lf) in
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
  word_at v (base+16) = sig ->
  Amd64Compiled.force_pieces (module_code_allocated md) = Some os -> In x (items md) -> ptr i os x = true ->
  (exists T row outside, (forall n, function_lower (shared_world V) n = ImageEnvironment.lower T n) /\
    RemoteSite.check_by raw V providers locate marks T i row outside os x = true) ->
  pc = (SelectDriver.start os x + off)%nat -> nth_error (emitted x) off = Some fast_line ->
  SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  get_reg S64 RSI v = base -> represents_memory w v (lc_mem l) ->
  mapped v = mapped u -> stack v + SelectReservation.reservation (Abi.fast_args args) = stack u -> tls v = tls parent ->
  (forall x, x < stack v \/ stack u <= x -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  (S pc < length code)%nat -> nth_error code pc = Some fast_line ->
  SelectMixedWire.packet (Abi.fast_args args) zs entry (stack entry + 8) ->
  fast_object w n = Some (sig,address_of (addr (files j)) q) ->
  word_at v base = address_of (addr (files j)) q -> foreign files locate relocate i fast_line v = Some (j,q) ->
  table A n = Some b -> find_fn (env (files j)) n = Some (Semantics.Defined (callee b)) ->
  direct_route L A (files j) call b q -> symbol_name b = impl_symbol sig (name_text n) -> Hit.good call (callee b) ->
  FastEvent.result_guard code pc args -> resume_suffix md os (S pc) ->
  (forall st m, let next := resume_at l call m st in channel_window md os (lc_frame next) (lc_callers next) rc (channels_of dest) (SelectReservation.reservation (Abi.fast_args args)) (S pc) /\
    exists y, SelectDriver.site os md y next (S pc)) ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E ge route c) c false l pc v.
Proof.
  intros outer lf f pm args n code k entry resume R Listing Policy Called Cut OriginSent Trace Actual Laws Facts Anchor Program Ready Honest Reach Replay Outside Origin
    State Back (K & ro & arrays & Heap & Homes & [Active _] & Older & Slots & Lock) Control LocalState Member Suffix Plan Ctx
    Framed Depth Home Res Act Dec BindingOk Pin Diff Owner Tag Built Item On (T & row & outside & Lower & Ok) Eq At Given Base Hist Map SP Thread Bytes BP Regs Bound Line
    Send Obj Word Foreign Table Find Route Symbol Good Guard Return Window.
  destruct Good as [Matched Name Ordinary Scalar Max Supported Allowed Match Params].
  pose proof (RemoteSite.saved_by raw V providers locate marks T i row outside os x off _ Ok At (or_introl eq_refl)) as One. rewrite <- Eq in One.
  destruct (RemoteSite.decoded_by raw V providers locate marks T i row outside os x ord eb pos op idx out p0 sig _ size cells need results _
    Ok Act Dec BindingOk) as (Sig & _ & _ & Hits & _).
  destruct (linked_fast w _ Honest n sig _ Obj) as (addr0 & gen & Lower0 & _ & _ & Read).
  rewrite Pin in Lower0. injection Lower0 as <-. pose proof (proj1 (Read _ _ Hist)) as Access.
  pose proof (proj1 (proj2 Cut)) as Site.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  destruct (SelectIndirectWords.fast_values _ _ _ _ _ _ _ _ _ _ Given Supported Allowed Match Params) as (ys & Conv & Sent).
  set (key := symbol_name b). set (inner := mkFunctionCall key (callee b) ys (lc_mem l) entry).
  assert (Amount : SelectRelease.packet_bytes inner = SelectReservation.reservation (Abi.fast_args args))
    by exact (proj1 (SelectIndirectWords.matching_layout _ _ Params)).
  destruct (SelectMixedWire.wire_layout (Abi.fast_args args)) as (_ & _ & Even & Nonneg & _).
  assert (Room : 0 <= SelectRelease.packet_bytes inner <= stack_slack - 16) by (rewrite Amount; exact (conj Nonneg Max)).
  destruct (PacketProtect.protect w md os a ge c priv l call b pl rc parent u ls K ro arrays v k key ys true Program Ready (BufferedBase.prior _ _ _ _ Ready) Honest Reach
    (SelectFreeLocated.invocation _ _ _ _ Site) State LocalState Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    Room ltac:(fold entry inner; now rewrite Amount) Map
    ltac:(fold entry inner; now rewrite Amount) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Clear & Links & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Frames & Preserved & Strict & Past & Rows & Pages & Live).
  fold entry in Saved,Child,Pos,Align,Low,Back',Prior,Clear,Context,Reg,Typed,Meta,Away,Live.
  fold inner in Pos.
  pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  set (J := SelectCrossMap.live w K entry (lc_mem l)) in Live.
  assert (Packet : SelectMixed.mixed rc parent u (view pm (lf_store lf)) (home_lower w J (lc_mem l) ro u) args xs zs).
  { clear -Given Live. induction Given; [constructor|now apply SelectMixed.scalar|]. apply SelectMixed.pointer; auto. }
  assert (Adapted : SelectGenericRead.adapted (home_lower w J (lc_mem l) ro u) (fn_params (callee b)) ys zs).
  { clear -Sent Live. induction Sent; constructor; auto. }
  assert (Nonnegative : 0 <= stack entry) by (apply (proj1 (get_reg_range S64 RSP entry))).
  pose proof (proj1 (BufferedBase.private_root _ _ _ _ Ready)) as Less. fold outer in Less.
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold outer in High,Low.
  destruct (here _ _ _ _ _ _ _ _ State) as (p & z & P0 & A0 & Body).
  change (Abi.lower_function (Abi.module_symbols md) f = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
  change (allocated_context (Abi.module_symbols md) f pl = Some z) in A0. rewrite Ctx in A0. injection A0 as <-.
  destruct (BufferedPush.call_space _ _ _ _ _ _ _ _ _ Ready Back Chain (body_frame _ _ _ _ _ Body)
    (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) Framed (entry_aligned _ _ _ _ _ _ _ _ State) Depth) as (Range & Floor & _).
  assert (Fit : stack entry + 8 + SelectRelease.packet_bytes inner <= stack outer) by lia.
  destruct (PacketAdmit.admit_indirect w md ge a c priv l call b pc (frame_link rc parent::ls) K ro arrays v key ys thread _
    rc parent u _ zs true Program Facts Ready Reach Replay Bound Line (ex_intro _ xs Packet)
    (conj Params (conj Adapted (conj Send Fit))) Child Low Align Back' Prior Clear Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [(Cont & _ & Valid & Source & _ & Wire & Enter) Registered].
  destruct (PointerCut.reached_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut)
    as (cfg & Path & Invoke & Values & Mem & h & block & tmp & Member0 & Block & Raw).
  assert (Edge : ImageExtended.body_edge files L i j).
  { exists h,block,n,(callee b). split; [exact Member0|]. split; [exact Block|]. split; [|exact (proj1 Route)].
    exists (site_result call),args. right; right. now exists (Tmp tmp). }
  set (links := frame_link rc parent :: ls).
  set (F := SelectContext.Context outer (BufferedOrigin.lent c) k links (SelectProjection.local_projection md (waiting_calls l call) links (lc_mem l) outer entry) K ro arrays (args_of (callee b))).
  set (childD := snapshot md (waiting_calls l call) links c inner (registered_frame w) (lent inner) K).
  assert (Ask : FastEvent.fast_ask_roots extra L w A (files j) c how call b xs ys (lc_mem l) pc v F thread childD q).
  { unfold FastEvent.fast_ask_roots. cbn zeta.
    assert (Kpc : address_of (addr A) (S pc) = k) by (rewrite Listing; reflexivity).
    assert (Code : SelectCrossEdge.code A = code) by (rewrite Listing; reflexivity).
    rewrite Kpc,Code,Base. split; [exact Matched|]. split; [exact Name|]. split; [exact Ordinary|].
    split; [exists cfg; exact (conj Path (conj Mem (conj Invoke Values)))|]. split; [exact Table|]. split; [exact Find|]. split; [exact Route|].
    split; [exists sig; exact (conj Sig (conj Symbol (conj Pin (conj Obj Tag))))|].
    exact (conj Access (conj Word (conj Conv (conj (conj Cont (conj Bound (conj Valid (conj Source (conj Line (conj Wire Enter))))))
      (conj Guard (conj Registered Scalar)))))). }
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & EqLimit & EqTLS).
  destruct (BufferedBase.private_root _ _ _ _ Ready) as (_ & _ & Th0 & Lim0 & _).
  destruct (BufferedBase.limits _ _ _ (BufferedBase.public _ _ _ _ Ready)) as (_ & ApartTLS & _).
  rewrite Th0 in EqTLS. rewrite Lim0 in EqLimit. fold outer in EqTLS,EqLimit,ApartTLS.
  assert (Enough : limit v <= stack v + SelectReservation.reservation (Abi.fast_args args)).
  { rewrite SP.
    assert (Same : limit v = limit parent).
    { unfold limit at 1. rewrite Thread, <- (SelectInv.current_limit _ _ _ _ _ _ _ _ State).
      apply Amd64Memory.read_at_agree. intros byte Index. apply Bytes. change (0 <= byte < 8) in Index. lia. }
    lia. }
  assert (Checked : JointInvariant.checked raw locate V providers i v).
  { do 5 eexists. split; [exact (PointerClass.agreement raw V providers i)|]. split; [exact (PointerClass.complete V T i Lower)|].
    split; [exact Hits|]. split; [exact Sig|]. split; [rewrite Base; exact Tag|exact Enough]. }
  apply as_tree. rewrite Policy.
  refine (CallerHit.transfer raw locate units relocate V providers library provide marks root first Gates Runtime evidence OrdinaryExit Linked Services i D _ c (BufferedBase.checked E w ge) _ _ BufferEntry.owned
    _ k os x off l pc v j q childD call b xs ys F thread Listing eq_refl Called Facts (or_intror eq_refl) _ Built Item On Eq At Cut (OriginSent Ordinary) Edge Foreign _ One _ Checked Ask Match _).
  - fold outer. lia.
  - unfold pushable. fold files A. rewrite Listing. split; [exact Bound|]. split; [lia|]. unfold accessible. rewrite Map.
    eapply BufferedScan.stack_word; [exact (BufferedBase.public _ _ _ _ Ready)|exact Back|fold outer; lia|fold outer; lia].
  - rewrite (proj1 (SelectIndirectWords.matching_layout _ _ Params)). exact Enough.
  - intros t o m _ Delivery Accepted Paid _.
    destruct (PointerCut.live_named_with raw V providers i locate units relocate library provide marks root first D c _ l call xs Gates Called Cut Ordinary) as (_ & _ & Waiting).
    destruct (LiveReturn.resume raw V providers i D c l call xs _ m Waiting Paid) as [Reserve Keep].
    destruct Paid as (Safe & Payment & _).
    destruct (PacketFastBack.back E w md os a ge route c priv l call b xs ys o m parent u pl rc ls K ro arrays k entry key t dest (S pc) (env (files j))
      Facts Anchor Links Preserved Program Ready Honest Reach Replay Outside Origin Control Reserve Trace Actual Laws Plan Ctx Framed Home Res State Back Saved Pos Child Prior Away Frames
      Site LocalState Args Ordinary Keep Context Delivery Accepted Payment Match Room Return ltac:(fold inner; rewrite Amount; exact (fun st => Window st m))) as (next & Step & Done).
    exists next. split; [now apply rt_step|]. destruct Return as (y & Y & InR & _).
    assert (Stop : cuts os md (S pc) = true).
    { apply existsb_exists. exists y. split; [exact Y|]. apply existsb_exists. exists (S pc). split; [now right|apply Nat.eqb_refl]. }
    rewrite Stop. now apply SelectRun.leaf.
Qed.
End Run.
