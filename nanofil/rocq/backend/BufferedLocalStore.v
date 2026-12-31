(** A checked store updates the local's payload at the offset named
    by the [[check]]. We use the machine address for the stack write
    and the reserved base for the IR write. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep SelectStoreLine SelectDriver
  SelectSpill SelectLiteral SelectScalar SelectInv SelectLiveness SelectLocalPrefix SelectLocalInit
  SelectLocalState SelectLocalPrivate SelectLocalRoots SelectLocalWrite SelectRetained.
From Backend Require Amd64IntegerPair SelectALU SelectLocalApart SelectRuntime SelectForwardKeep SelectAuxPrivate.
From Backend Require SelectReserved.
From Backend Require Import SelectRouting.
From Backend Require SelectStoreResult.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require RootLocalNext RootLocalWrite RootLocalPrivate RootCarry RootSaved PacketRoot PacketTransfer Ledger OpenLocated.

From Backend Require BufferedLocalNext BufferedLocalWrite BufferedLocalPrivate.
Lemma store_local_by {how : BufferedOrigin.binding} {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) (mode : routing a) ge c inner sites rep s f pl rc st last locals cs b ins
    locs rest j m fuel u v q id size base obj root off d width k z pc n al :
  let lo := layout_of md in let pm := lo_place lo f in
  let l := cursor f st locals cs b ins j m fuel in
  let before := cursor f last locals cs b (RawStore width 0 d (Tmp q) :: locs ++ rest) j m fuel in
  let p := at_slot s (ls_payload obj)+off in let lines := rraw_store rc width d in
  let finish := (pc + length lines)%nat in
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  SelectRuntime.origin_links w rt -> In (IFunc f) md ->
  pm = allocated_placement f pl rc -> scalar_store_size width = Some z -> Semantics.width_value_class width = Some k ->
  store_operand pm rc (PacketTransfer.physical c) s u k d -> body pm rc s st u -> SelectALU.unchanged u v RAX ->
  get_reg S64 RAX v = p -> accessible z p u = true -> grant (PacketTransfer.physical c) lo l p (operand_size z) Write ->
  operand_size z <= n -> access_res m (Values.addr base+off) (Obj base) n Write al = Some ok ->
  prepared_insts locs = [] -> local_path ge lo [] l before -> only_ghosts st last -> located_operands lo before ->
  lookup q (view pm last) = Some (WPtr (mkPtr (Values.addr base+off) (Obj base))) -> raw_address (Values.addr base+off) 0 = Values.addr base+off ->
  declarations ins = [] -> declarations rest = [] ->
  In (id,size) (local_objects f) -> lookup id locals = Some (Some base) -> layout_ok f pl rc id size = true ->
  storage rc id = Some (obj,root) -> installed (SelectRuntime.local_space w) rc s u m id size base ->
  0 <= off -> off+n <= size -> fuel < 0 -> active_frame w md os a inner s l u ->
  BufferedOrigin.buffered c = true -> (exists start, BufferedBase.current w md os a how ge sites [] c inner l start u) ->
  OpenLocated.open_reached OutsideStep md ge c l -> Ledger.account w (call_memory c) m -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < finish)%nat -> cuts os md i = false) -> ordinary_cut os md finish ->
  (forall mem, exists y, site os md y (cursor f last locals cs b rest j mem fuel) finish) ->
  (forall next t, (exists y, site os md y next finish) -> BufferedBase.current w md os a how ge sites [] c inner next finish t ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep (PacketTransfer.physical c) next finish t) ->
  run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge lo (cuts os md) rep (PacketTransfer.physical c) false l pc v.
Proof.
  intros lo pm l before p lines finish Plan Ctx Origins MemberF Pm Width Class Operand Body Same Address Access Grant Size Pass
    Skip Path Ghost Typed ProofWord Exact Start End Member Lookup Layout Storage Installed Low High Neg Active
    Adapter [start Inv] Reach Account Here Inside [Boundary Begin] Site Leaf.
  pose proof Inv as [Facts Outside Origin Program Initial Replay Back Anchor _ _ Roots Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (ghost_body _ _ _ _ _ _ Ghost Body) as Image.
  pose proof (Amd64IntegerPair.integer_access_ok _ _ _ _ Write _ _ Write Size eq_refl Pass) as Allowed.
  rewrite <- Address in Access,Grant.
  destruct (store_trace a (PacketTransfer.physical c) lo l v rc d width z k pm last s ge u Width Class Operand (preserve_body _ _ _ _ _ _ Same Image)
    ltac:(intros name src E; subst d; exact (Typed name src (or_introl eq_refl))) (proj1 (proj2 Same)) Access Grant)
    as (val & Eval & Trace).
  pose proof (raw_store_path ge lo f last locals cs b locs rest j m fuel width z d q (Values.addr base+off) 0 k _ _ val
    Skip Width Class Eval ProofWord Exact Allowed) as Done.
  set (next := cursor f last locals cs b rest j (store_bytes m (Values.addr base+off) (operand_size z) val) fuel).
  assert (Full : local_path ge lo [] l next) by (eapply rt_trans; [exact Path|exact Done]).
  set (exit := fun (dst : option target) l' t => dst = None /\ l' = next /\ rep (PacketTransfer.physical c) next finish t).
  pose proof (store_nonempty rc width z d Width) as Nonempty.
  assert (Stop : match lines with [] => cuts os md pc | _ => false end = false) by (unfold lines; destruct (rraw_store _ _ _); congruence).
  pose proof (SelectStoreResult.store_stays mode rc width d z Width) as Local.
  rewrite <- Stop. refine (segment_local mode (PacketTransfer.physical c) ge lo
    (cuts os md) rep exit finish l _ _ _ l v Local (rt_refl _ _ _) Here eq_refl Inside _).
  { intros dst l' t i _ [-> [-> Result]] Target. cbn [destination] in Target. subst i. now split. }
  refine (trace_fragment a (PacketTransfer.physical c) lo l ge pc _ v _ exit Nonempty Trace _).
  intros t (mid & data & [B [M Reg]] & -> & Bits). exists next. split; [exact (local_run _ _ _ _ _ Full)|].
  split; [reflexivity|]. split; [reflexivity|]. destruct Same as (Bytes & Map & Other). rewrite Bytes in B. rewrite Map in M.
  set (stored := set_bytes (write_at z (bytes mid) (get_reg S64 RAX v) data) mid).
  assert (Store : forall y, bytes stored y = write_bytes (operand_size z) (bytes u) p val y).
  { intros y. unfold stored. cbn [set_bytes bytes]. rewrite Address,B,<- (write_at_wrap _ _ _ data y),Bits. apply write_at_wrap. }
  assert (Private : forall y, ~ SelectLocalApart.occupies s obj root y -> bytes stored y = bytes u y).
  { intros y Away. rewrite Store. apply write_bytes_outside.
    unfold layout_ok in Layout. rewrite Storage in Layout. rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Layout.
    unfold SelectLocalApart.occupies,p,at_slot in *. lia. }
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct Roots as (K & ro & arrays & Heap & [Exclude Homes] & Cells & Wait & Scanned & Lock).
  destruct (SelectForwardKeep.follow_body_member _ _ _ _ _ _ K ro u Valid Plain Reads Env (BufferedBase.member _ _ _ Ready) Initial Full Cells) as [Reached New].
  pose proof Installed as (Lo & Hi & _ & Region & Own & _).
  assert (Has : local_objects f <> []) by (intro Bad; now rewrite Bad in Member).
  pose proof (BufferedLocalWrite.retain_write w md c l next u K ro arrays base size off (operand_size z) val (m_aux m) (atomic_address m) Ready ltac:(destruct (proj1 (proj2 (Live Has))) as [Fn|Nested]; [left; now rewrite <- Fn|now right])
    (proj1 Lo) Hi Region Own (Exclude id size base Member Lookup) Low ltac:(lia) (fun _ _ => conj eq_refl eq_refl) eq_refl Heap) as Kept.
  rewrite Pm in Image.
  assert (Regs : forall r, SelectALU.observed r -> r <> RAX -> get_reg S64 r mid = get_reg S64 r u).
  { intros r Obs Ne. now rewrite Reg,Other. }
  pose proof (proj1 (body_frame _ _ _ _ _ Body)) as BP.
  assert (BP' : get_reg S64 RBP stored = stack s - 8) by (rewrite <- BP; exact (Regs _ (or_introl eq_refl) ltac:(discriminate))).
  assert (Alive : SelectLocalState.live w md c next stored).
  { eapply after_write; [exact BP|exact BP'|exact Plan|exact Ctx|exact Live|exact Start|exact End|exact Member|exact Lookup|exact Storage|exact Low|lia|exact Allowed|exact Store]. }
  assert (Later : SelectRuntime.metadata_kept w u stored -> SelectLocalHomes.local_homes w md c next stored K ro).
  { intros Meta pl' rc' P C F y k' d' o r Y At Test Found i I.
    change (Abi.lower_function (Abi.module_symbols md) f = Some pl') in P. rewrite Plan in P. injection P as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some rc') in C. rewrite Ctx in C. injection C as <-.
    specialize (Homes pl rc Plan Ctx F y k' d' o r Y At Test Found i I).
    assert (Same : contents s stored (ls_aux o-8-8*i) = contents s u (ls_aux o-8-8*i)).
    { apply read_at_agree. intros delta A. change (0 <= delta < 8) in A.
      pose proof (Z.div_mod (ls_padded o) 8 ltac:(lia)). pose proof (Z.mod_pos_bound (ls_padded o) 8 ltac:(lia)).
      destruct (name_eqb id y) eqn:E.
      - apply name_eqb_true in E. subst y. rewrite Storage in Found. injection Found as <- <-.
        rewrite Store. apply write_bytes_outside. unfold layout_ok in Layout. rewrite Storage in Layout.
        rewrite !andb_true_iff,!Z.leb_le,!Z.eqb_eq in Layout. unfold p,at_slot in *. lia.
      - apply Private. eapply SelectLocalApart.apart; [exact Layout|exact Storage|exact Y|now apply name_eqb_false|exact Found|].
        left. unfold at_slot. lia. }
    rewrite BP in Homes. rewrite BP'. unfold contents,at_slot in Same. rewrite Same. eapply home_change; [exact Homes|reflexivity|auto|auto|auto|exact Meta]. }
  assert (Older : suspended_demands w md c next u K ro).
  { destruct Wait as (links & Waiting & Prefix). exists links. split; [|exact Prefix].
    pose proof (SelectReserved.local_low w md c l u pl rc id size base b ins j eq_refl Live Plan Ctx Member Lookup) as Bound.
    eapply SelectReserved.waiting_below; [exact Waiting|intros i r F; exists r; split; auto|intros; reflexivity| |].
    - intros y Y. cbn [lc_callers next l cursor] in Y,Bound. cbn [lc_mem lc_callers next cursor store_aux store_bytes m_bytes m_aux].
      rewrite (proj2 (Z.leb_gt (Values.addr base+off) y) ltac:(lia)),?(proj2 (Z.eqb_neq y (Values.addr base+off)) ltac:(lia)). now split.
    - intros lw0 cap H. eapply home_change; [exact H|reflexivity|auto|auto|auto|intros; now split]. }
  destruct (BufferedLocalPrivate.after_private w md os a c inner s f pl rc l last locals cs b rest j (store_bytes m (Values.addr base+off) (operand_size z) val) fuel u stored K ro arrays id size obj root
    Setup Plan Ctx eq_refl eq_refl Active Image Layout Storage M Private
    (fun r => Regs _ (or_intror (or_intror (ex_intro _ r eq_refl))) ltac:(destruct r; discriminate))
    (Regs _ (or_introl eq_refl) ltac:(discriminate)) (Regs _ (or_intror (or_introl eq_refl)) ltac:(discriminate)) Kept Exclude New Older Origins Valid MemberF Scanned Lock
    (SelectAuxPrivate.live_headers w md c l _ _ _ _ Live (here _ _ _ _ _ _ _ _ Active) ltac:(discriminate) Plan Ctx) Alive Later) as [Frame Resident].
  assert (Run : frame_ready next).
  { split; [reflexivity|]. split; [intro No; now elim (Has No)|]. split; [exact Neg|intros; discriminate]. }
  destruct (BufferedLocalNext.advance OutsideStep w md os a ge c inner sites s l start u next finish stored f pl rc last id size obj root
    Adapter Inv Reach Account Full Active Frame Resident Alive Run Begin eq_refl eq_refl eq_refl Plan Ctx Layout Storage Image M Private
    (fun r => Regs _ (or_intror (or_intror (ex_intro _ r eq_refl))) ltac:(destruct r; discriminate))
    (Regs _ (or_introl eq_refl) ltac:(discriminate)) (Regs _ (or_intror (or_introl eq_refl)) ltac:(discriminate))) as (Now & Open & Paid).
  exact (Leaf next stored (Site _) Now Open Paid).
Qed.
