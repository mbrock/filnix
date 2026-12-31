(** Pointers that the caller needs after an atomic load must survive
    the call. The caller saved them on the stack, and neither the
    [[check]] nor the argument moves changed those bytes. *)

From Stdlib Require Import List Bool String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitInst Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64Checks Amd64File Amd64LoopGuard Amd64AuditTransfer
  Amd64AuditRegisters Amd64Labels Amd64AuditCompiler Amd64Compiled Amd64StaticUsesLines Located LocatedAllocation
  Gimso SelectTerms SelectRep SelectRuntime SelectRetained SelectFile SelectFragment SelectReturn
  SelectDriver SelectStack SelectGetter SelectCold SelectGetterFrame SelectFootprint SelectRoutes
  SelectInv SelectCopy SelectRuntimePoll SelectPoll SelectPollRoots SelectPollStep SelectMap SelectMoves
  SelectAtomicSetup SelectAtomicRead SelectAtomicCall SelectAtomicFrame.
From Backend Require SelectTrace SelectPollFrame SelectMapLocal.
From Backend Require Import SelectRouting.
From Backend Require RootAtomicSetup RootAtomicRead RootAtomicCall RootAtomicFrame RootSaved RootKind
  RootScan PacketRoot PacketTransfer ProviderRoot BufferEntry ColdOrigin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem atomic_roots_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c inner ge (mode : routing a) rep pc u z
    w md K ro arrays s f st locals cs b ins j m fuel pl rc loc base cap x index d :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in let cut := cuts os md in
  let run := run_by mode (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) cut rep c in
  validated md -> compiles_to_amd64 md (output_lines os) -> honest w rt -> RootSaved.setup w md c inner ->
  returns_outside a c /\ RootKind.support w md os a mode c -> In (IFunc f) md -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> SelectPollFrame.check pm rc = true ->
  active_frame w md os a inner s l u -> PacketRoot.backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released ->
  symbol_address rt (origin_label (cx_name (rc_cx rc)) "c") = Some loc -> 0 <= loc < size_modulus S64 ->
  lower_on K m ro u base cap -> access_res m x cap 8 Read 8 = Some ok ->
  bytes z = bytes u -> mapped z = mapped u -> body pm rc s st z ->
  get_reg S64 RAX z = x -> get_reg S64 RCX z = base -> reaches mode c pc z ->
  placed_at (output_lines os) pc (pointer_load_effect (rc_cx rc) b index AtomicRead ++ rflight_store rc d) ->
  (forall i, (pc < i <= pc+5)%nat -> cut i = false) ->
  (forall t more arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    get_reg S64 RAX t = atomic_addr m x -> PacketRoot.backed c t -> active_frame w md os a inner s next t ->
    private_change (call_machine inner) u t ->
    retained_on w md c l t more ro arr -> demands w md K m ro t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K ro -> mapped_slots w outer K m t -> lock_state w (bytes t) (tls outer) = released ->
    home_lower w more m ro t (get_reg S64 RDX t) (aux_at m x) ->
    (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
    (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
    (forall e, slot_ok rc s u e -> contents s t e = contents s u e) ->
    placed_at (output_lines os) (pc+5)%nat (Layout.ins "mov" "q" [reg "rdx";reg "rcx"] :: rflight_store rc d) ->
    run false l (pc+5)%nat t) -> run false l pc z.
Proof.
  intros outer sy pm l cut run Valid Comp H Setup Out Fn Plan Ctx Check State Map Heap Live Wait Scanned Free
    Symbol Size Root Pass B M Body AX CX Reach Here Inside Done.
  pose proof (RootSaved.ready _ _ _ _ Setup) as Ready.
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror Ready))) as Preserve.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Setup)) as Below.
  destruct (RootSaved.root _ _ _ _ Setup) as (_ & (_ & _ & _ & _ & T & Lim & Top & _) & _).
  destruct (RootSaved.limits _ _ _ _ Setup) as (_ & Apart & _).
  fold outer in Below,T,Lim,Top,Apart.
  assert (Saved : top (call_machine inner) = top outer).
  { change (top_link (call_machine inner) (call_machine inner) = top_link outer outer). unfold top_link. now rewrite T. }
  assert (WaitIn : suspended_demands w md inner l u K ro).
  { unfold suspended_demands in Wait |- *. cbv zeta in Wait |- *. unfold top_link in Top |- *. now rewrite T,Top. }
  set (r := tested z (tls s) (fun _ => false)).
  assert (Thread : tls r = tls s).
  { change (get_reg S64 RDI (set_reg S64 RDI (tls s) z) = tls s).
    rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  destruct (setup_frame pm rc s st z (fun _ => false) (tls s) 0 (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body))
    as (Homes & Frame & _). fold r in Homes,Frame.
  assert (Rep : body pm rc s st r) by now constructor.
  assert (Current : active_frame w md os a inner s l r).
  { eapply keep_frame_metadata; [| |exact State|exists pl,rc; split; [exact Plan|now split]|reflexivity|exact M|reflexivity|intros y _; now rewrite <- B].
    - eapply private_metadata_by; [exact Preserve|]. intros y _. split; [now rewrite <- B|now rewrite <- M].
    - destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
      destruct (chain_bounds _ _ _ _ _ _ Chain) as (Hi & Lo & TLS). lia. }
  destruct (suspended_at _ _ _ _ _ _ _ _ Current) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS). fold outer in High,Limit,TLS.
  pose proof (area _ _ _ _ _ _ _ _ Current _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame_by outer pm rc s st r Apart
    (fun p => RootScan.stack_word _ _ _ outer p Ready ltac:(intros y Y; reflexivity)) Check Area Rep ltac:(lia) ltac:(lia) ltac:(lia)
    (entry_aligned _ _ _ _ _ _ _ _ Current) Thread) as (Range & Align & Protect & NZ & Address & _ & End & Sep & _).
  fold outer in Range,Sep. assert (Framed : rc_framed rc = true /\ fits_signed S32 (eight - cx_base (rc_cx rc)) = true).
  { unfold SelectPollFrame.check in Check. rewrite !andb_true_iff in Check. tauto. }
  destruct Framed as [Framed Disp].
  assert (Low : stack r <= top r).
  { rewrite (proj1 (previous _ _ _ Frame Framed Thread)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  set (arg := arguments z). set (v := restore (rc_cx rc) arg loc).
  change (effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) arg = top r + 8) in Address.
  refine (RootAtomicSetup.setup_by a mode ge _ cut rep c l pc z _ b index d rc loc Disp Symbol _ _ Reach Here _ _).
  - fold arg. rewrite Address. left. cbn [PacketTransfer.physical call_machine]. fold outer. unfold stack_slack. lia.
  - fold arg. rewrite Address. apply (RootScan.stack_word w md c); [exact Ready| |fold outer; unfold stack_slack; lia|fold outer; lia].
    intros y L. change (mapped z y = mapped (call_machine c) y). rewrite M. now apply Map.
  - intros. apply Inside. lia.
  - intros i Eq Arrive Tail. destruct (placed_cons _ _ _ _ Tail) as [Call Moves].
    assert (Store : bytes v = write_at S64 (bytes u) (top r+8) (wrap S64 loc)).
    { unfold v,restore. rewrite Address. cbn [set_bytes set_reg bytes]. now rewrite <- B. }
    assert (Private : private_change outer u v).
    { intros y Away. split; [rewrite Store; apply write_bytes_outside; change (y < top r+8 \/ top r+8+8 <= y); unfold stack_slack in *; lia|now rewrite <- M]. }
    refine (RootAtomicCall.invoke_by w md a mode ge _ cut rep c l i u v K ro arrays base cap x Ready H Comp Out Heap Root Pass M Private _ Align _ _ Arrive Call _).
    + change (limit outer <= stack r <= stack outer). lia.
    + change (get_reg S64 RDI (set_reg S64 RDI (get_reg S64 RAX z) z) = x).
      rewrite get_set_reg_same by easy. now rewrite wrap_small by apply get_reg_range.
    + change (get_reg S64 RSI arg = base). unfold arg,arguments. rewrite get_set_reg_same by easy. now rewrite wrap_small by apply get_reg_range.
    + intros t more arr Regs Mapped Bytes Value Grow Handles Old New Lower.
      change (forall y, ~ (limit outer - stack_slack <= y < stack r) -> bytes t y = bytes v y) in Bytes.
      assert (Change : private_change outer u t).
      { intros y Away. split; [rewrite Bytes by lia; exact (proj1 (Private y Away))|rewrite Mapped; now rewrite <- M]. }
      assert (Inner : private_change (call_machine inner) u t).
      { intros y Away. split; [rewrite Bytes,Store by lia; apply write_bytes_outside; change (y < top r+8 \/ top r+8+8 <= y); unfold stack_slack in *; lia|rewrite Mapped; now rewrite <- M]. }
      assert (Keep : intact w inner r t).
      { refine (RootAtomicFrame.atomic_intact w inner s r t rc _ ltac:(lia) (links _ _ _ _ _ _ _ _ Current) Frame Framed Thread TLS
          ltac:(lia) Low ltac:(lia) High _ Mapped _).
        - eapply private_metadata_by; [exact Preserve|]. intros y Away. destruct (Change y Away) as [D F]. split; [now rewrite D,<- B|now rewrite F,<- M].
        - intros reg Clean. rewrite Regs by exact Clean. destruct reg; try reflexivity; exfalso; apply Clean; simpl; auto 9.
        - intros y Away Outside. rewrite Bytes,Store,<- B by lia.
          apply write_bytes_outside. change (y < top r+8 \/ top r+8+8 <= y). lia. }
      assert (Origin : word_at t (top r+8) = loc).
      { transitivity (word_at v (top r+8)).
        - apply read_at_agree. intros y Y. cbn in Y. apply Bytes. lia.
        - unfold word_at. rewrite Store,read_write_at_same,wrap_wrap. now apply wrap_small. }
      assert (BP : get_reg S64 RBP r = get_reg S64 RBP u).
      { rewrite (proj1 Frame). symmetry. destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & _ & _ & Body').
        exact (proj1 (body_frame _ _ _ _ _ Body')). }
      assert (Before : retained_on w md c l r K ro arrays).
      { eapply retained_change_by; [exact Preserve|exact Heap|exact M|intros y _; split; [now rewrite <- B|now rewrite <- M]]. }
      destruct (suspended_at _ _ _ _ _ _ _ _ State) as (prior & First & Earlier).
      assert (All : waiting_all w md K m ro r cs ls).
      { refine (waiting_at w md inner l r K ro s ls Chain (here _ _ _ _ _ _ _ _ Current) Parents _).
        eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ r First B)|exact (here _ _ _ _ _ _ _ _ Current)|].
        eapply waiting_change; [exact First|exact (waiting_at _ _ _ _ _ _ _ _ _ First (here _ _ _ _ _ _ _ _ State) Earlier WaitIn)|reflexivity|apply same_rows|
          intros y _; split; [now rewrite <- B|now rewrite <- M]|intros y _; now rewrite <- B]. }
      assert (Label : symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (word_at t (top r+8))).
      { rewrite Origin. now rewrite (context_name _ _ _ _ Plan Ctx) in Symbol. }
      assert (BackR : PacketRoot.backed c r) by (intros y L; change (mapped z y = mapped (call_machine c) y); rewrite M; now apply Map).
      assert (BackT : PacketRoot.backed c t) by (intros y L; rewrite Mapped; exact (BackR y L)).
      pose proof (SelectMapLocal.same_words _ _ _ _ u r B M Scanned) as Words.
      pose proof (proj1 (RootScan.active_shape w md os rt a inner c s l r K ro arrays Valid Setup (linked_origins _ _ H) BackR Fn Current Before (proj1 Words))) as Shape.
      destruct (returned_by w md os rt a inner c s f st locals cs b ins j m fuel r t pl rc ls K ro K ro st arrays
        Preserve (linked_origins _ _ H) Fn T Saved (Z.lt_le_incl _ _ Below) Shape
        ltac:(apply (RootScan.stack_word _ _ _ t _ Ready BackT); fold outer; unfold stack_slack; lia) Before Words Current
        (RootSaved.backing _ _ _ _ Setup _ BackR) Chain Parents Plan Ctx Framed Rep Protect NZ Low
        ltac:(lia) ltac:(lia) ltac:(lia) Keep (or_intror Label) (intact_meta _ _ _ _ Keep)
        ltac:(split; [auto|]; split; auto) (same_demands _ _ _ _ _ u r _ B M BP Live) All)
        as (Back & After & Suspended & Active & Slots).
      * replace (S i) with (pc+5)%nat in * by lia. rewrite Inside by lia.
        apply (Done t more arr Value BackT After Inner New Active Suspended Slots); try assumption.
        -- exact (eq_trans (proj2 (PacketRoot.Generic.private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free).
        -- intros e Good. transitivity (contents s r e); [|unfold contents; now rewrite <- B].
           pose proof (convention_after w inner s r t Keep (eq_trans Thread TLS) (proj1 Frame) ltac:(lia) High ltac:(lia)) as Conv.
           refine (proj1 (stack_kept _ _ _ _ (proj1 Conv) (at_slot s e) _)).
           unfold stack_word. rewrite (proj1 (previous _ _ _ Frame Framed Thread)).
           change (reg64_at r RSP) with (stack r). change (reg64_at r RBP) with (get_reg S64 RBP r).
           rewrite (proj1 Frame),(proj1 (proj2 Frame)). pose proof (slot_origin _ _ _ _ Good Framed).
           pose proof (slot_range _ _ _ _ Good). unfold at_slot in *. lia.
Qed.
