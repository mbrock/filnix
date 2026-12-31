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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Theorem atomic_roots_by {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge (mode : routing a) rep pc u z
    w md K ro arrays s f st locals cs b ins j m fuel pl rc loc base cap x index d :
  let outer := call_machine c in let sy := Abi.module_symbols md in let pm := function_placement sy f in
  let l := at_inst f st locals cs b ins j m fuel in let cut := cuts os md in
  let run := run_by mode (OutsideStep:=OutsideStep) FileCall.owned result ge (layout_of md) cut rep c in
  validated md -> compiles_to_amd64 md (output_lines os) -> honest w rt -> SelectRuntime.ready w md c ->
  returns_outside a c /\ services mode w md c -> In (IFunc f) md -> Abi.lower_function sy f = Some pl ->
  allocated_context sy f pl = Some rc -> SelectPollFrame.check pm rc = true ->
  active_frame w md os a c s l u -> backed c u -> retained_on w md c l u K ro arrays ->
  demands w md K m ro u (lc_frame l) (get_reg S64 RBP u) [] -> suspended_demands w md c l u K ro ->
  mapped_slots w outer K m u -> lock_state w (bytes u) (tls outer) = released ->
  symbol_address rt (origin_label (cx_name (rc_cx rc)) "c") = Some loc -> 0 <= loc < size_modulus S64 ->
  lower_on K m ro u base cap -> access_res m x cap 8 Read 8 = Some ok ->
  bytes z = bytes u -> mapped z = mapped u -> body pm rc s st z ->
  get_reg S64 RAX z = x -> get_reg S64 RCX z = base -> reaches mode c pc z ->
  placed_at (output_lines os) pc (pointer_load_effect (rc_cx rc) b index AtomicRead ++ rflight_store rc d) ->
  (forall i, (pc < i <= pc+5)%nat -> cut i = false) ->
  (forall t more arr, let next := at_inst f (after_poll st t) locals cs b ins j m fuel in
    get_reg S64 RAX t = atomic_addr m x -> backed c t -> active_frame w md os a c s next t ->
    retained_on w md c l t more ro arr -> demands w md K m ro t (lc_frame l) (get_reg S64 RBP t) [] ->
    suspended_demands w md c l t K ro -> mapped_slots w outer K m t -> lock_state w (bytes t) (tls outer) = released ->
    home_lower w more m ro t (get_reg S64 RDX t) (aux_at m x) ->
    (forall h, K h -> more h) -> (forall k i, SelectFootprint.handles K k i -> SelectFootprint.handles more k i) ->
    (forall h r, object_region h (m_regions m) = Some r -> r_life r = Live -> more h -> K h) ->
    (forall e, slot_ok rc s u e -> contents s t e = contents s u e) ->
    placed_at (output_lines os) (pc+5)%nat (Layout.ins "mov" "q" [reg "rdx";reg "rcx"] :: rflight_store rc d) ->
    run false l (pc+5)%nat t) -> run false l pc z.
Proof.
  intros outer sy pm l cut run Valid Comp H Ready Out Fn Plan Ctx Check State Map Heap Live Wait Scanned Free
    Symbol Size Root Pass B M Body AX CX Reach Here Inside Done.
  set (r := tested z (tls s) (fun _ => false)).
  assert (Thread : tls r = tls s).
  { change (get_reg S64 RDI (set_reg S64 RDI (tls s) z) = tls s).
    rewrite get_set_reg_same by easy. apply wrap_small,get_reg_range. }
  destruct (setup_frame pm rc s st z (fun _ => false) (tls s) 0 (body_homes _ _ _ _ _ Body) (body_frame _ _ _ _ _ Body))
    as (Homes & Frame & _). fold r in Homes,Frame.
  assert (Rep : body pm rc s st r) by now constructor.
  assert (Current : active_frame w md os a c s l r).
  { eapply keep_frame_local; [exact Ready|exact State|exists pl,rc; split; [exact Plan|now split]|reflexivity|exact M|reflexivity|intros y _; now rewrite <- B]. }
  destruct (suspended_at _ _ _ _ _ _ _ _ Current) as (ls & Chain & Parents).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS). fold outer in High,Limit,TLS.
  pose proof (area _ _ _ _ _ _ _ _ Current _ _ Plan Ctx) as Area.
  destruct (SelectPollFrame.slow_frame w md c pm rc s st r Ready Check Area Rep High Limit TLS
    (entry_aligned _ _ _ _ _ _ _ _ Current) Thread) as (Range & Align & Protect & NZ & Address & _ & End & Sep & _).
  fold outer in Range,Sep. assert (Framed : rc_framed rc = true /\ fits_signed S32 (eight - cx_base (rc_cx rc)) = true).
  { unfold SelectPollFrame.check in Check. rewrite !andb_true_iff in Check. tauto. }
  destruct Framed as [Framed Disp].
  assert (Low : stack r <= top r).
  { rewrite (proj1 (previous _ _ _ Frame Framed Thread)), (proj1 (proj2 Frame)).
    pose proof (proj1 (exit_link _ _ _ Area Framed)). unfold frame_link,at_slot. lia. }
  set (arg := arguments z). set (v := restore (rc_cx rc) arg loc).
  change (effective_address (mkAddress RBP (eight - cx_base (rc_cx rc))) arg = top r + 8) in Address.
  refine (setup_by a mode ge _ cut rep c l pc z _ b index d rc loc Disp Symbol _ _ Reach Here _ _).
  - fold arg. rewrite Address. left. fold outer. unfold stack_slack. lia.
  - fold arg. rewrite Address. apply (SelectTrace.stack_word w md c); [exact Ready| |fold outer; unfold stack_slack; lia|fold outer; lia].
    intros y L. change (mapped z y = mapped (call_machine c) y). rewrite M. now apply Map.
  - intros. apply Inside. lia.
  - intros i Eq Arrive Tail. destruct (placed_cons _ _ _ _ Tail) as [Call Moves].
    assert (Store : bytes v = write_at S64 (bytes u) (top r+8) (wrap S64 loc)).
    { unfold v,restore. rewrite Address. cbn [set_bytes set_reg bytes]. now rewrite <- B. }
    assert (Private : private_change outer u v).
    { intros y Away. split; [rewrite Store; apply write_bytes_outside; change (y < top r+8 \/ top r+8+8 <= y); unfold stack_slack in *; lia|now rewrite <- M]. }
    refine (invoke_by w md a mode ge _ cut rep c l i u v K ro arrays base cap x Ready H Comp Out Heap Root Pass M Private _ Align _ _ Arrive Call _).
    + change (limit outer <= stack r <= stack outer). lia.
    + change (get_reg S64 RDI (set_reg S64 RDI (get_reg S64 RAX z) z) = x).
      rewrite get_set_reg_same by easy. now rewrite wrap_small by apply get_reg_range.
    + change (get_reg S64 RSI arg = base). unfold arg,arguments. rewrite get_set_reg_same by easy. now rewrite wrap_small by apply get_reg_range.
    + intros t more arr Regs Mapped Bytes Value Grow Handles Old New Lower.
      change (forall y, ~ (limit outer - stack_slack <= y < stack r) -> bytes t y = bytes v y) in Bytes.
      assert (Keep : intact w c r t).
      { refine (atomic_intact w md c s r t rc Ready (links _ _ _ _ _ _ _ _ Current) Frame Framed Thread TLS
          (proj1 Range) Low ltac:(lia) High _ Mapped _).
        - intros reg Clean. rewrite Regs by exact Clean. destruct reg; try reflexivity; exfalso; apply Clean; simpl; auto 9.
        - intros y Away Outside. rewrite Bytes,Store,<- B by exact Away.
          apply write_bytes_outside. change (y < top r+8 \/ top r+8+8 <= y). lia. }
      assert (Origin : word_at t (top r+8) = loc).
      { transitivity (word_at v (top r+8)).
        - apply read_at_agree. intros y Y. cbn in Y. apply Bytes. lia.
        - unfold word_at. rewrite Store,read_write_at_same,wrap_wrap. now apply wrap_small. }
      assert (BP : get_reg S64 RBP r = get_reg S64 RBP u).
      { rewrite (proj1 Frame). symmetry. destruct (here _ _ _ _ _ _ _ _ State) as (pl' & rc' & _ & _ & Body').
        exact (proj1 (body_frame _ _ _ _ _ Body')). }
      assert (Before : retained_on w md c l r K ro arrays).
      { eapply retained_change; [exact Ready|exact Heap|exact M|intros y _; split; [now rewrite <- B|now rewrite <- M]]. }
      destruct (suspended_at _ _ _ _ _ _ _ _ State) as (prior & First & Earlier).
      assert (All : waiting_all w md K m ro r cs ls).
      { refine (waiting_at w md c l r K ro s ls Chain (here _ _ _ _ _ _ _ _ Current) Parents _).
        eapply waiting_intro; [exact (chain_bytes _ _ _ _ _ _ r First B)|exact (here _ _ _ _ _ _ _ _ Current)|].
        eapply waiting_change; [exact First|exact (waiting_at _ _ _ _ _ _ _ _ _ First (here _ _ _ _ _ _ _ _ State) Earlier Wait)|reflexivity|apply same_rows|
          intros y _; split; [now rewrite <- B|now rewrite <- M]|intros y _; now rewrite <- B]. }
      assert (Label : symbol_address rt (origin_label (name_text (fn_name f)) "c") = Some (word_at t (top r+8))).
      { rewrite Origin. now rewrite (context_name _ _ _ _ Plan Ctx) in Symbol. }
      destruct (returned w md os rt a c s f st locals cs b ins j m fuel r t pl rc ls K ro K ro st arrays
        Valid Ready (linked_origins _ _ H) Fn Before (SelectMapLocal.same_words _ _ _ _ u r B M Scanned) Current
        ltac:(intros y L; change (mapped z y = mapped (call_machine c) y); rewrite M; now apply Map) Chain Parents Plan Ctx Framed Rep Protect NZ Low
        ltac:(lia) (proj1 Range) Sep Keep (or_intror Label) (intact_meta _ _ _ _ Keep)
        ltac:(split; [auto|]; split; auto) (same_demands _ _ _ _ _ u r _ B M BP Live) All)
        as (Back & After & Suspended & Active & Slots).
      * replace (S i) with (pc+5)%nat in * by lia. rewrite Inside by lia.
        apply (Done t more arr Value Back After New Active Suspended Slots); try assumption.
        -- assert (Change : private_change outer u t).
           { intros y Away. split; [rewrite Bytes by lia; exact (proj1 (Private y Away))|rewrite Mapped; now rewrite <- M]. }
           exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free).
        -- intros e Good. transitivity (contents s r e); [|unfold contents; now rewrite <- B].
           pose proof (convention_after w c s r t Keep (eq_trans Thread TLS) (proj1 Frame) (proj1 Range) High Sep) as Conv.
           refine (proj1 (stack_kept _ _ _ _ (proj1 Conv) (at_slot s e) _)).
           unfold stack_word. rewrite (proj1 (previous _ _ _ Frame Framed Thread)).
           change (reg64_at r RSP) with (stack r). change (reg64_at r RBP) with (get_reg S64 RBP r).
           rewrite (proj1 Frame),(proj1 (proj2 Frame)). pose proof (slot_origin _ _ _ _ Good Framed).
           pose proof (slot_range _ _ _ _ Good). unfold at_slot in *. lia.
Qed.

(** For one file every step follows the file schedule. *)
Definition atomic_roots {OutsideStep : OpenIR.effect} {result : FileCall.exit_contract} {rt os} (a : addresses rt (output_lines os)) c ge hs :=
  @atomic_roots_by OutsideStep result rt os a c ge (FileRun a hs).
