(** The caller passes the list address, its [[lower]], the argument
    size and its alignment. After the helper returns, the caller reads
    the argument and saves it in the destination's allocated homes. *)
From Backend Require BufferedCursorCall BufferedCursorPointer BufferedCursorScalar.
From Backend Require SelectLiteralCursor BufferedHelper.
From Backend Require OpenLocated Ledger BufferEntry.
From Backend Require BufferedBase BufferedFrame BufferedOrigin BufferedUpdate FixedPublic FixedSender.

From Stdlib Require Import List String ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import SelectRouting Text Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64File Amd64AllocatedHome Located LocatedAllocation
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectFragment Emit Amd64Compiled Amd64Labels
  Amd64StaticUsesLines Amd64EmitListing SelectLayout SelectDriver Amd64AuditCompiler Amd64AuditEffect
  Amd64Survives SelectMoves SelectLoadForm SelectRoutes SelectWindows SelectLoad SelectLet SelectCompare
  SelectInv LocatedNeed SelectTyped SelectTerms SelectAllocForm SelectLiveness SelectStack SelectPollRoots
  SelectSpill SelectFlightInputs SelectALU SelectExternal SelectCursorForm SelectCursorSite SelectCursorHeap
  SelectCursorMoves SelectRootedReload SelectCursorCall SelectCursorPointer SelectCursorScalar SelectCursorPayload.
From Backend Require SelectRuntime SelectPollPath SelectPair SelectMapLocal SelectSnapshot SelectCursorRead.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

From Backend Require Import SelectConsume RootCursorCall RootCursorPointer RootCursorScalar.
From Backend Require RootLane RootCarry RootSaved RootReadFacts RootPaths RootRoutes RootPollMoves PacketTransfer PacketRoot ProviderLoan RootKind AdapterCases RootUpdate ColdOrigin.
Theorem row {how : BufferedOrigin.binding} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (mode : routing a) c :
  BufferedOrigin.buffered c = true ->
  SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> forall x l pc u inner, site os md x l pc -> reaches mode c pc u -> fam_consume x = true ->
  BufferedBase.current w md os a how ge (BufferedBase.support w md os a mode) [] c inner l pc u ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned (BufferedBase.result OutsideStep w ge) ge (layout_of md) (cuts os md)
    (BufferedBase.either w md os a how OutsideStep ge mode c) c false l pc u.
Proof.
  intros Test Honest Built Labels x l pc u inner Site Machine Ok Inv OpenPath Account.
  apply orb_true_iff in Ok as [Ok|Literal].
  2: { destruct Inv as [Facts Outside _ _ _ _ _ Anchor _ Phase (K & ro & arr & Heap & _) _ _].
       pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
       pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
       assert (Compiled : compiles_to_amd64 md (output_lines os)) by (exists os; auto).
       refine (SelectLiteralCursor.run w md os a ge mode BufferEntry.owned _ c inner (PacketTransfer.physical c) x l pc u
         Honest Built Literal Site Machine _ _ (BufferedBase.preserve _ _ _ Ready) _ _ _).
       - intros ->. destruct Phase as [[_ Phase]|[Suffix _]]; [exact Phase|now elim (SelectFamilies.fresh_cut md os Built x (proj1 Site))].
       - intros s B. exact (proj1 (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor B)).
       - now exists K,ro,arr.
       - exact (RootRoutes.run_trace_from_by a mode ge _ _ _ c l pc u).
       - exact (fun p v => BufferedHelper.line w md a mode ge _ _ _ c l p v helper Ready Honest Compiled Outside). }
  destruct (consume_shape _ Ok) as (ord & eb & pos & idx & k & q & n & d & Act & Source & Check & No & Dest).
  pose proof (proj1 Site) as X. destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
  unfold source_ok,cursor_home in Source. rewrite !andb_true_iff in Source. destruct Source as [Empty [[Kept Kind] Loc]].
  unfold SelectInvoke.no_local_objects in Empty. destruct (local_objects _) eqn:Objects; [|discriminate].
  pose proof Inv as [_ _ _ _ _ _ _ _ _ Phase _ _ _].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct Site as (_ & _ & _ & Match). unfold matches in Match. rewrite Act in Match.
       destruct (lf_at _) as [|name [pred|]|]; try contradiction.
       destruct Match as [[-> _]|[Resume _]]; [now elim (SelectFamilies.fresh_cut md os Built x X)|].
       assert (NoneLeft : resumes os md x = []).
       { apply no_resumes. apply Forall_forall. intros line InL. apply forallb_forall with (x:=line) in No; [|exact InL].
         exact (uninterrupted_outside _ _ _ (fun name => runtime_external _ _ name Built) No). }
       rewrite NoneLeft in Resume. contradiction. }
  refine (SelectCursorSite.cursor_window w md os a x inner l pc u ord eb pos idx _ (Let d k VaArg [Tmp q]) _ Built Act eq_refl No Site Phase _).
  intros s st locals cs b lead trail rest j m fuel Eq Lead Trail Control Frame Here Open [Stop Begin] Next. subst l.
  pose proof Inv as [Facts Outside Origin (Valid & Plain & Reads & Env) Path Replay Map Anchor _ _ Roots Locals _].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (FixedPublic.inputs _ _ _ _ Valid Facts) as Inputs.
  pose proof (BufferedBase.preserve _ _ _ Ready) as Preserve.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Frame)) as [Bounds SavedAnchor].
  destruct (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & TLS & _ & Top & _).
  set (phys := PacketTransfer.physical c).
  destruct Roots as (K & ro & arr & Heap & Exclude & (Live & Retained & Homes) & Parents & Scanned & Free).
  set (lo := layout_of md). set (f := fn x). set (pm := lo_place lo f). set (rc := context x).
  set (seq := Let d k VaArg [Tmp q] :: trail ++ rest) in *.
  set (l := cursor f st locals cs b (lead ++ seq) j m fuel) in *.
  set (cur := cursor f st locals cs b seq j m fuel).
  pose proof (local_locations ge lo [] f st locals cs b lead seq j m fuel Lead) as Strip.
  destruct (RootPollMoves.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env (proj1 Inputs) Path Strip Live) as (_ & Reach & Current).
  destruct (locate _ _) as [src|] eqn:Src; [|discriminate]. destruct (slot _ _) as [e|] eqn:Slot; [|discriminate].
  pose proof (temp_member _ _ _ Kind) as Member.
  destruct (reached_live_member _ _ _ _ Valid Plain Reads Env (proj1 Inputs) Reach) as (state & Link & _ & History).
  assert (Need : needed f (Exec b seq j) q) by (apply operand; destruct k; now left).
  destruct (needed_pointer_inputs _ _ _ _ _ _ Valid Plain Env Inputs Link History Member Need) as ([addr cap] & Read).
  change (read_temp pm st q P = Some (WPtr (mkPtr addr cap))) in Read.
  assert (Word : lookup q (view pm st) = Some (WPtr (mkPtr addr cap))) by (rewrite (pointer_view _ _ _ _ Valid At Member); exact Read).
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of,f,rc. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Body : body pm rc s st u).
  { destruct (here _ _ _ _ _ _ _ _ Frame) as (p & r & P0 & C0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some p) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some r) in C0. rewrite Ctx in C0. injection C0 as <-. exact Body. }
  rewrite Pm in Body,Read.
  destruct (pair a phys lo l x s st u q addr cap e src Bounds Body
    (fun n k h => slots _ _ _ _ _ _ _ _ Frame _ _ n k h Plan Ctx) Kept Kind Src Slot Read) as (Low & Range & A & B).
  fold rc f in Low. rewrite <- Pm in Read,Low,Body.
  pose proof (Current q (mkPtr addr cap) Member Need ltac:(simpl; tauto) Read e Low) as Root.
  rewrite (proj1 (body_frame _ _ _ _ _ Body)) in Root.
  set (lw := contents s u e). change (SelectRuntime.home_lower w K m ro u lw cap) in Root.
  assert (Size : va_cell k = Some (n,8) /\ 0 <= n < two32 /\ Z.max 8 n = 8).
  { destruct Dest as [(-> & -> & _)|([->|[->| ->]] & -> & _)]; vm_compute; easy. }
  destruct Size as (Size & Fit & Al). assert (Class : k = W \/ (k = L \/ k = Double) \/ k = P) by tauto.
  set (prefix := rload rc (Tmp q) L "a" ++ rlower_load rc (Tmp q) "rcx" ++ setup n).
  set (tail := rva_arg_load rc (eb_label eb) (decimal idx) k d).
  assert (Code : emitted x = prefix ++ ins0 "call" [plt helper] :: tail).
  { unfold emitted,prefix,tail,rc. rewrite Act. cbn [reinst_lines rpinst_lines flat_map raction_lines]. unfold rflight_load.
    rewrite app_nil_r,<- !app_assoc. reflexivity. }
  set (rep := BufferedBase.either w md os a how OutsideStep ge mode c).
  assert (Exit : forall out r next, let last := cursor f out locals cs b rest j next fuel in
    local_path ge lo [d] l last -> BufferedBase.anchor w md os a how c inner r -> active_frame w md os a inner s last r ->
    FixedSender.backed c r -> resident w md c last r ->
    run_by (ProviderLoan.restricted a mode) (OutsideStep:=OutsideStep) FileCall.owned (fun _ => BufferedBase.result OutsideStep w ge c) ge lo (cuts os md)
      (ProviderLoan.next a mode OutsideStep (BufferedBase.result OutsideStep w ge) ge lo c (cuts os md) rep) phys
      (cuts os md (pc + List.length (emitted x))%nat) last (pc + List.length (emitted x))%nat r).
  { intros out r next last More Held Active Back Resident. rewrite Stop. apply as_tree,SelectRun.leaf.
    unfold ProviderLoan.next. rewrite Stop. apply as_tree,SelectRun.leaf.
    destruct (Next out next) as [AfterFrame Later]. pose proof (BufferedFrame.shape _ _ _ _ _ _ _ _ Held) as (_ & _ & _ & _ & _ & _ & Keep).
    eapply (BufferedUpdate.advance (how:=how)); [exact Test|exact Inv|exact OpenPath|exact Account|exact More|reflexivity|exact Back|exact Keep|exact Active|exact Resident| |exact AfterFrame|exact Begin|exact Later].
    intros Has. exact (False_rect _ (Has Objects)). }
  rewrite Code in Here,Open,Exit. rewrite length_app in Open,Exit. cbn [List.length] in Open,Exit.
  destruct (placed_split _ _ _ _ Here) as [First Tail]. destruct (placed_cons _ _ _ _ Tail) as [Call Lines].
  assert (Lower : wrap S64 lw = lw) by (apply wrap_small,read_at_range).
  pose proof (trace_prefix a phys lo l _ _ _ _ _ A (trace_prefix a phys lo l _ _ _ _ _ B (pass a phys lo l u addr lw n Range Lower Fit))) as Moves.
  refine (RootRoutes.run_trace_from_by a mode ge lo (cuts os md) _ c l pc u prefix _ _ Moves First ltac:(intros; apply Open; lia) _).
  { intros line InLine machine0. unfold prefix in InLine. rewrite !in_app_iff in InLine.
    destruct InLine as [Load|[LowerLine|Args]].
    - unfold rload in Load. destruct (nm_find q (rc_reg rc)); [|unfold with_slot in Load; destruct (slot (rc_cx rc) (KTmp q))];
        destruct Load as [<-|[]]; apply ordinary_here; discriminate.
    - unfold rlower_load,lower_load,slot_load,with_slot in LowerLine. destruct (slot (rc_cx rc) (KLower (KTmp q)));
        destruct LowerLine as [<-|[]]; apply ordinary_here; discriminate.
    - destruct Args as [<-|[<-|[<-|[<-|[]]]]]; apply ordinary_here; discriminate. }
  intros z <- Reaches. set (v := arguments u addr lw n). set (g := thread_view (call_machine c) v).
  assert (After : active md s l g).
  { exists (lowered x),rc. split; [exact Plan|]. split; [exact Ctx|].
    destruct Body as [H (BP & SP & TP & Callee & Saved)]. constructor.
    - intros y r h T AtH. specialize (H y r h T AtH). destruct h as [[]| |]; exact H.
    - unfold frame. repeat split; try assumption. intros [] D Miss; exact (Callee _ D Miss). }
  assert (New : active_frame w md os a inner s l g) by (eapply BufferedLane.keep_private; [exact Setup|exact Frame|exact After|reflexivity|reflexivity|reflexivity|intros y Away; reflexivity]).
  pose proof (retained_change_by _ _ _ _ _ v _ _ _ Preserve Heap eq_refl ltac:(intros; now split)) as Actual.
  assert (Input : SelectRuntime.cursor_input w K m ro arr v (mkPtr addr cap) k).
  { split; [exact (history_at _ _ _ _ _ _ _ _ Actual)|].
    split; [exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ Actual)))))|].
    split; [exact (retained_heap _ _ _ _ _ _ _ _ Actual)|].
    assert (Len : wrap S64 n = n) by (apply wrap_small; change (0 <= n < 2^64); unfold two32 in Fit; lia).
    split; [change (addr = wrap S64 (wrap S64 addr)); now rewrite !Range|]. split.
    - change (SelectFootprint.lower_on K m ro v (wrap S64 (wrap S64 lw)) cap). rewrite !Lower.
      refine (proj1 (home_evidence w K m ro v lw cap _)). eapply home_change; [exact Root|reflexivity|auto|auto|auto|intros; now split].
    - change (va_cell k = Some (wrap S64 (wrap S64 n),Z.max 8 (wrap S64 (wrap S64 n)))). now rewrite !Len,Al. }
  assert (Compiled : compiles_to_amd64 md (output_lines os)) by (exists os; auto).
  refine (BufferedCursorCall.cursor_call_by (how:=how) a c inner ge mode _ _ v w md K ro arr s f st locals cs b lead (trail ++ rest) j m fuel _ _ d k q _ n
    Valid Compiled Honest Setup (SavedAnchor g ltac:(unfold local_bytes; intros; reflexivity)) Outside At Plan Ctx _ New Map _ _ _ _ Lead Word Class Size Input (Reaches Machine) Call _).
  - change (SelectPollFrame.check pm rc = true). rewrite Pm. exact Check.
  - exact (retained_change_by _ _ _ _ _ g _ _ _ Preserve Heap eq_refl ltac:(intros; now split)).
  - exact (same_demands _ _ _ _ _ u g _ eq_refl eq_refl eq_refl Live).
  - destruct (suspended_at _ _ _ _ _ _ _ _ Frame) as (ls & Chain & Saved).
    assert (Swap : forall t, suspended_demands w md c l t K ro <-> suspended_demands w md inner l t K ro).
    { intros. unfold suspended_demands. cbn zeta. unfold top_link in Top |- *. now rewrite TLS,Top. }
    apply Swap in Parents. apply Swap.
    eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ g Chain eq_refl)|exact After|].
    eapply waiting_change; [exact Chain|exact (waiting_at _ _ _ _ _ _ _ _ _ Chain (here _ _ _ _ _ _ _ _ Frame) Saved Parents)|
      reflexivity|apply same_rows|intros; now split|intros; reflexivity].
  - exact (SelectMapLocal.same_words _ _ _ _ u g eq_refl eq_refl Scanned).
  - intros t base value next after Cap KeptBase AX DX Get Regions Held Back Active World Demands Wait Scan Lock.
    pose proof (SelectCursorRead.payload m (mkPtr addr cap) K ro arr u base (retained_heap _ _ _ _ _ _ _ _ Heap) KeptBase Cap
      _ q b (trail ++ rest) j d k n value next Word Class Size Get) as Allowed.
    assert (Unlock : SelectRuntime.lock_state w (bytes t) (tls (call_machine c)) = SelectRuntime.released) by (rewrite Lock; exact Free).
    destruct Dest as [(-> & -> & Dest)|([Kw|[Kl|Kd]] & N & Temp & Keep & Wide & Place)].
    { assert (Len : List.length tail = 13%nat).
      { change (11 + List.length (rflight_store (context x) d) = 13)%nat. now rewrite (SelectSnapshot.pair_length _ _ Dest). }
      rewrite Len in Open,Exit. rewrite Open by lia.
      refine (ProviderLoan.transfer a mode OutsideStep (BufferedBase.result OutsideStep w ge) ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false _ _ _ _).
      refine (BufferedCursorPointer.pointer_tail (how:=how) w md os a ge (ProviderLoan.restricted a mode) _ x c inner s st locals cs b lead trail rest j m next fuel d q _ _ t K ro arr base value
        (local_label (rc_cx rc) (eb_label eb) (decimal idx) "va_none") (local_label (rc_cx rc) (eb_label eb) (decimal idx) "va_have")
        Valid Plain Reads Env Honest Setup Path X Dest Objects Lead Trail Word Allowed Cap KeptBase AX DX Get Regions Held Back Active World Demands Wait Scan Unlock Labels Lines
        ltac:(intros; apply Open; lia) _).
      intros out r last Local. replace (S (pc + List.length prefix) + 13)%nat with (pc + (List.length prefix + S 13))%nat by lia.
      exact (Exit out r next Local). }
    all: subst k; subst n; assert (Len : List.length tail = 2%nat) by
      (unfold tail,rva_arg_load,rstore_key,slot_store,with_slot; unfold has_location in Place; fold rc in Place;
        destruct (nm_find d (rc_reg rc)); [reflexivity|destruct (slot (rc_cx rc) (KTmp d)); [reflexivity|discriminate]]).
    all: rewrite Len in Open,Exit; rewrite Open by lia;
      refine (ProviderLoan.transfer a mode OutsideStep (BufferedBase.result OutsideStep w ge) ge lo c (cuts os md) rep (cuts os md) (fun _ H => H) false _ _ _ _);
      refine (BufferedCursorScalar.scalar_tail (how:=how) w md os a ge (ProviderLoan.restricted a mode) _ x c inner s st locals cs b lead trail rest j m next fuel d q _ _ _ t K ro arr base value
        Valid Plain Reads Env Honest Setup Path Control X ltac:(auto) Temp Keep Wide Place Objects Lead Trail Word Allowed Cap KeptBase AX Get Regions Held Back Active World Demands Wait Scan Unlock Lines
        ltac:(apply Open; lia) _).
    all: intros out r last Local; replace (S (S (S (pc + List.length prefix)))) with (pc + (List.length prefix + S 2))%nat by lia;
      exact (Exit out r next Local).
Qed.
