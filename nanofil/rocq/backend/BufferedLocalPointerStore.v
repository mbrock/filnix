(** A pointer store writes the [[lower]] and the address without a
    call to the collector. We check both writes against the local's
    layout before restoring the invariant at the next instruction. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep SelectDriver SelectMoves
  SelectSpill SelectLiteral SelectScalar SelectInv SelectLiveness SelectLocalPrefix SelectLocalInit
  SelectLocalState SelectLocalPrivate SelectLocalRoots SelectLocalWrite SelectRetained SelectReturn
  SelectLocalPairStore SelectLocalForm SelectLocalPairSource SelectLocalShadow.
From Backend Require Amd64IntegerPair SelectALU SelectLocalApart SelectRuntime SelectForwardKeep SelectAuxPrivate.
From Backend Require SelectReserved.
From Backend Require Import SelectRouting.
From Backend Require SelectAccessSetup.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require RootLocalNext RootLocalWrite RootLocalPrivate RootCarry RootSaved PacketRoot PacketTransfer Ledger OpenLocated.

From Backend Require BufferedLocalNext BufferedLocalWrite BufferedLocalPrivate.
Lemma write_local_by {how : BufferedOrigin.binding} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge c inner sites rep s x st last locals cs b ins
    locs rest j m fuel u v q id size base obj root off src pc :
  let f := fn x in let rc := context x in let pl := lowered x in
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in let raw := RawStorePointer 0 src (Tmp q) [LowerWrite;AddressWrite] in
  let before := cursor f last locals cs b (raw :: locs ++ rest) j m fuel in
  let p := at_slot s (ls_payload obj)+off in let h := at_slot s (ls_aux obj)+8+off in
  let lines := flat_map (local_store_eff_lines rc src) [LowerWrite;AddressWrite] in let finish := (pc + length lines)%nat in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  SelectRuntime.origin_links w rt -> In (IFunc f) md -> pm = allocated_placement f pl rc ->
  (match src with Tmp d => pointer_home x d = true | Const 0 => True | _ => False end) ->
  body pm rc s st u -> SelectALU.unchanged u v RAX -> slot_ok rc s u (ls_aux obj-8-off) ->
  get_reg S64 RAX v = p -> get_reg S64 RDX v = h -> accessible S64 p u = true -> accessible S64 h u = true ->
  (forall t, FileCall.owned (PacketTransfer.physical c) m t p 8 Write) -> (forall t, FileCall.owned (PacketTransfer.physical c) m t h 8 Write) ->
  access_res m (Values.addr base+off) (Obj base) 8 Write 8 = Some ok ->
  prepared_insts locs = [] -> local_path ge lo [] l before -> only_ghosts st last -> located_operands lo before ->
  lookup q (view pm last) = Some (WPtr (mkPtr (Values.addr base+off) (Obj base))) -> raw_address (Values.addr base+off) 0 = Values.addr base+off ->
  declarations ins = [] -> declarations rest = [] ->
  In (id,size) (local_objects f) -> lookup id locals = Some (Some base) -> layout_ok f pl rc id size = true ->
  storage rc id = Some (obj,root) -> installed (SelectRuntime.local_space w) rc s u m id size base ->
  0 <= off -> off+8 <= size -> off mod 8 = 0 -> fuel < 0 -> active_frame w md os a inner s l u ->
  BufferedOrigin.buffered c = true -> (exists start, BufferedBase.current w md os a how ge sites [] c inner l start u) ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) m -> lines <> [] -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < finish)%nat -> cuts os md i = false) -> ordinary_cut os md finish ->
  (forall mem, exists y, site os md y (cursor f last locals cs b rest j mem fuel) finish) ->
  (forall next t, (exists y, site os md y next finish) -> BufferedBase.current w md os a how ge sites [] c inner next finish t ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep (PacketTransfer.physical c) next finish t) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) rep (PacketTransfer.physical c) false l pc v.
Proof.
  intros f rc pl lo pm l raw before p h lines finish Plan Ctx Origins At Pm Home Body Same Shadow PAddr HAddr Access Aux Own Priv Pass
    Skip Run Ghost Typed Word Exact Start End Member Lookup Layout Storage Installed Low High Align Neg Active
    Adapter [start Inv] Reach Account Nonempty Here Inside [Boundary Begin] Site Leaf.
  pose proof Inv as [Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.member _ _ _ Ready) as MemberC.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (Bounds & _).
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct Roots as (K & ro & arrays & Heap & [Exclude Homes] & Cells & Wait & Scanned & Lock).
  destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env MemberC Path Run Cells) as [_ Current].
  pose proof (ghost_body _ _ _ _ _ _ Ghost Body) as Image.
  pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Area.
  destruct (pair_source w md ge s x last locals cs b (locs ++ rest) j m fuel u v src q K ro id size obj root off
    Pm Layout Storage Low High Shadow Area Image Same Home Typed Current) as (addr & lw & tag & Input & Eval & Small & Root & Apart).
  pose proof (preserve_body _ _ _ _ _ _ Same Image) as After.
  destruct Same as (Bytes & Map & Reg).
  assert (Frame : exit_area rc s v).
  { destruct Area as [A B C D E F G H I]. constructor; try assumption. intros z J. unfold accessible. rewrite Map. now apply G. }
  pose proof (write_pair a (PacketTransfer.physical c) lo l rc s v p h src addr lw Bounds Frame (proj1 (body_frame _ _ _ _ _ After)) Input Apart PAddr HAddr
    ltac:(unfold accessible; now rewrite Map) ltac:(unfold accessible; now rewrite Map) Own Priv) as Trace.
  set (value := wrap S64 addr). set (mem := store_aux (store_bytes m (Values.addr base+off) 8 value) (Values.addr base+off) tag).
  set (next := cursor f last locals cs b rest j mem fuel).
  assert (Full : local_path ge lo [] l next).
  { eapply rt_trans; [exact Run|]. eapply rt_trans; [|exact (local_locations ge lo [] f last locals cs b locs rest j mem fuel Skip)].
    apply rt_step. split; [|split; [reflexivity|split; [reflexivity|intros name _ []]]].
    eapply lstep_local with (s0:=last) (s1:=last) (s2:=last)
      (c':=mkConfig (Semantics.mkFrame f (view pm last) locals None (Exec b (locs ++ rest) j)) (callers_of lo cs) mem fuel);
      try apply loses_same; try reflexivity.
    - apply step_next. unfold before,raw,cursor. cbn [Semantics.step config_of with_store c_frame frame_of fr_at fr_doomed c_mem
        lc_frame lc_mem lf_at lf_doomed inst_step fr_env value_x lf_store lf_fn].
      fold pm. change (value_x ge (view pm last) P src = Some (WPtr (mkPtr value tag))) in Eval.
      rewrite Eval,Word. cbn [word_at_class ptr_addr ptr_cap]. now rewrite Exact,Pass.
    - apply writes_same. }
  set (exit := fun (dst : option target) l' t => dst = None /\ l' = next /\ rep (PacketTransfer.physical c) next finish t).
  assert (Stop : match lines with [] => cuts os md pc | _ => false end = false) by (destruct lines; congruence).
  assert (Local : stays_on mode lines).
  { intros op Seen t. unfold lines in Seen. cbn [flat_map local_store_eff_lines] in Seen.
    repeat rewrite in_app_iff in Seen. destruct Seen as [[A|[<-|[]]]|[[B|[<-|[]]]|[]]].
    - exact (SelectAccessSetup.lower_stays a mode _ _ _ _ A t).
    - apply ordinary_here. discriminate.
    - exact (SelectAccessSetup.word_load_stays a mode _ _ _ _ B t).
    - apply ordinary_here. discriminate. }
  rewrite <- Stop. refine (segment_local mode (PacketTransfer.physical c) ge lo
    (cuts os md) rep exit finish l _ _ _ l v Local (rt_refl _ _ _) Here eq_refl Inside _).
  { intros dst l' t i _ [-> [-> Result]] Target. cbn [destination] in Target. subst i. now split. }
  refine (trace_fragment a (PacketTransfer.physical c) lo l ge pc _ v _ exit Nonempty Trace _).
  intros t <-. exists next. split; [exact (local_run _ _ _ _ _ Full)|]. split; [reflexivity|]. split; [reflexivity|].
  set (stored := pair_stored v p h addr lw). set (data := set_bytes (write_at S64 (bytes u) p value) u).
  assert (Fit : size <= ls_padded obj /\ ls_aux obj = ls_payload obj + ls_padded obj + 8).
  { unfold layout_ok in Layout. rewrite Storage in Layout. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Layout. lia. }
  assert (Keep : forall z, z < h \/ h+8 <= z -> bytes stored z = bytes data z).
  { intros z Away. unfold stored,pair_stored,data. cbn [set_reg set_bytes bytes]. rewrite Bytes.
    unfold write_at,write_bytes. cbn [size_bytes]. destruct (_ && _); [reflexivity|]. destruct (_ && _) eqn:E; [|reflexivity].
    rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E. cbn in E. lia. }
  assert (Same : forall z, (z < h \/ h+8 <= z) -> (z < p \/ p+8 <= z) -> bytes stored z = bytes u z).
  { intros z A B. rewrite Keep by exact A. apply write_bytes_outside. exact B. }
  assert (Private : forall z, ~ SelectLocalApart.occupies s obj root z -> bytes stored z = bytes u z).
  { intros z Away. apply Same; unfold SelectLocalApart.occupies,p,h,at_slot in *; lia. }
  assert (Written : read_at S64 (bytes stored) h = lw).
  { unfold stored,pair_stored. cbn [set_reg set_bytes bytes]. rewrite read_write_at_apart; [now rewrite read_write_at_same|].
    left. change (h+8 <= p). unfold h,p,at_slot. lia. }
  pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
  assert (BP' : get_reg S64 RBP stored = stack s - 8) by exact (proj1 (body_frame _ _ _ _ _ After)).
  assert (Alive : SelectLocalState.live w md c next stored).
  { eapply shadow_live with (u:=data); [exact BP|exact BP'|exact Plan|exact Ctx| |exact End|exact Layout|exact Storage|exact Low|exact High|exact Keep].
    eapply after_write; [exact BP|exact BP|exact Plan|exact Ctx|exact Live|exact Start|exact End|exact Member|exact Lookup|exact Storage|exact Low|exact High| |intros; reflexivity].
    exact (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write (Z.le_refl _) eq_refl Pass). }
  destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env MemberC Path Full Cells) as [Reached New].
  pose proof Installed as (Lo & Hi & _ & Region & OwnBytes & _).
  assert (Has : local_objects f <> []) by (intro Bad; now rewrite Bad in Member).
  assert (Kept : retained_on w md c next u K ro arrays).
  { refine (BufferedLocalWrite.retain_write w md c l next u K ro arrays base size off 8 value (m_aux mem) (atomic_address mem) Ready ltac:(destruct (proj1 (proj2 (Live Has))) as [Fn|Nested]; [left; now rewrite <- Fn|now right])
      (proj1 Lo) Hi Region OwnBytes (Exclude id size base Member Lookup) Low High _ eq_refl Heap).
    intros z Away. unfold mem. cbn [store_aux store_bytes m_aux atomic_address].
    rewrite (proj2 (Z.eqb_neq z (Values.addr base+off)) ltac:(lia)). split; reflexivity. }
  rewrite Pm in Image.
  assert (Older : suspended_demands w md c next u K ro).
  { destruct Wait as (links & Waiting & Prefix). exists links. split; [|exact Prefix].
    pose proof (SelectReserved.local_low w md c l u pl rc id size base b ins j eq_refl Live Plan Ctx Member Lookup) as Bound.
    eapply SelectReserved.waiting_below; [exact Waiting|intros i r F; exists r; split; auto|intros; reflexivity| |].
    - intros y Y. cbn [lc_callers next l cursor] in Y,Bound. cbn [lc_mem lc_callers next cursor mem store_aux store_bytes m_bytes m_aux].
      rewrite (proj2 (Z.leb_gt (Values.addr base+off) y) ltac:(lia)),?(proj2 (Z.eqb_neq y (Values.addr base+off)) ltac:(lia)). now split.
    - intros lw0 cap H. eapply home_change; [exact H|reflexivity|auto|auto|auto|intros; now split]. }
  assert (Regs : forall r, get_reg S64 (home_register r) stored = get_reg S64 (home_register r) u).
  { intros r; transitivity (get_reg S64 (home_register r) v); [destruct r; reflexivity|apply Reg; [right; right; now exists r|destruct r; discriminate]]. }
  destruct (BufferedLocalPrivate.after_private w md os a c inner s f pl rc l last locals cs b rest j mem fuel u stored K ro arrays id size obj root
    Setup Plan Ctx eq_refl eq_refl Active Image Layout Storage Map Private Regs
    (Reg _ (or_introl eq_refl) ltac:(discriminate)) (Reg _ (or_intror (or_introl eq_refl)) ltac:(discriminate)) Kept Exclude New Older Origins Valid At Scanned Lock
    (SelectAuxPrivate.live_headers w md c l _ _ _ _ Live (here _ _ _ _ _ _ _ _ Active) ltac:(discriminate) Plan Ctx) Alive
    (shadow_homes w md c f pl rc st last locals cs b ins rest j m fuel s u stored id size base obj root off value tag lw K ro
      BP BP' Plan Ctx Live Start Homes Member Lookup Layout Storage Low High Align Pass Root Written Same)) as [Final Resident].
  assert (FrameReady : frame_ready next).
  { split; [reflexivity|]. split; [intro No; now elim (Has No)|]. split; [exact Neg|intros; discriminate]. }
  destruct (BufferedLocalNext.advance OutsideStep w md os a ge c inner sites s l start u next finish stored f pl rc last id size obj root
    Adapter Inv Reach Account Full Active Final Resident Alive FrameReady Begin eq_refl eq_refl eq_refl Plan Ctx Layout Storage Image Map Private Regs
    (Reg _ (or_introl eq_refl) ltac:(discriminate)) (Reg _ (or_intror (or_introl eq_refl)) ltac:(discriminate))) as (Now & Open & Paid).
  exact (Leaf next stored (Site _) Now Open Paid).
Qed.
