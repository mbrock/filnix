(** An indirect call into another file has no local thunk. The caller
    protects its own frame at the call, lends the callee the space below
    it and recovers its saved words from the same registration. *)

From Stdlib Require Import List ZArith Lia Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance ExternalMachine.
From Backend Require Import SelectFootprint Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler
  Amd64AllocatedHome Amd64StaticUsesLines Located LocatedAllocation Gimso SelectRep SelectFile SelectStack
  SelectCall SelectDriver SelectRuntime SelectInv SelectRetained SelectProjection SelectInvoke SelectMoves SelectResult
  SelectPacket SelectFragment SelectAdapterFrame SelectAdapterCopy SelectAdapterCall OpenIR OpenLocated OpenReplay
  SelectImport SelectImportResult SelectImportRoots SelectImportEntry SelectImportSegment SelectStubRoots
  SelectIndirectLink SelectIndirectCall SelectIndirectFrame SelectIndirectEntry SelectIndirectExit SelectIndirectResume SelectIndirectFast SelectImportLane.
From Backend Require SelectGenericSend SelectSuspended SelectFreeFast SelectFreeLocated SelectFree SelectMapLocal
  SelectGenericRead SelectIndirectWords SelectMixed SelectMixedWire SelectReservation SelectRelease SelectLibraryRun SelectFreeHeap.
Import ListNotations.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Definition pending_names (fast : bool) dest := if fast then match dest with General (Pair d) => [d] | _ => [] end else [].

Lemma read_fast K ro m src r k t o : compatible_result src (Abi.result_ret r) ->
  FileCall.registers K ro m src k t o -> caller_registers m t K ro (Abi.result_ret r) k (observed r o).
Proof.
  intros Match Regs.
  assert (Read : FileCall.registers K ro m (Abi.result_ret r) k t o).
  { destruct Match as [<-|[[-> ->]|[-> ->]]]; exact Regs. }
  destruct r as [|d ty|]; try (now left). destruct ty; try (now left).
  destruct o as [[x| |]| | | | | | | |]; try (now left).
  destruct Read as [Clear <-]. right. split; [reflexivity|]. split; [exact Clear|].
  unfold observed,LinkedIR.observed,get_reg. now rewrite wrap_narrower by (cbn; lia).
Qed.

Theorem run_import {result : FileCall.exit_contract} {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs c l call b tag adapter base sig pc v block q
    parent u pl rc dest xs zs exc retok finish :
  let lo := layout_of md in let outer := call_machine c in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in let fast := sig =? tag in
  let code := output_lines os in let k := address_of a (S pc) in let entry := push_address v k in
  let symbol := if fast then symbol_name b else adapter in let lines := copy_lines rc dest exc retok finish in
  let last := (S pc + length lines)%nat in let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  (allow_locals = true -> is_free_name n = false -> InitialCaps.sources_ok ge xs (lc_mem l) /\
    (forall o m, OutsideStep ge call xs (lc_mem l) o m -> E_safe ge call xs (lc_mem l) o m)) ->
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ sites_for w md c a -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a c parent l u -> backed c u -> resident w md c l u -> frame_ready l -> (allow_locals = false -> local_objects f = []) ->
  SelectLocalState.live w md c l u ->
  In (IFunc f) md -> In block (fn_blocks f) -> In (RawCall (site_result call) (Tmp q) args) (b_insts block) ->
  SelectSuspended.call_suffix resume -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  dynamic_home pm rc dest -> site_result call = binding_of rc dest -> indirect_site ge (config_of lo l) call ->
  function_lower w n = Some base -> indirect_row w md a ge n base b tag adapter -> promise OutsideStep w md a ge n base b tag adapter ->
  Abi.call_signature (site_result call) args = Some sig -> SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  SelectIndirectWords.supported args ->
  let pop := if fast then SelectReservation.reservation (Abi.fast_args args) else 0 in
  (length args <= 32)%nat -> 0 <= pop <= stack_slack - 16 -> get_reg S64 RSI v = base -> represents_memory w v (lc_mem l) ->
  mapped v = mapped u -> stack v + pop = stack u -> tls v = tls parent ->
  (forall x, (if fast then x < stack v \/ stack u <= x else ~ cc parent x) -> bytes v x = bytes u x) -> get_reg S64 RBP v = get_reg S64 RBP u ->
  (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) u) ->
  (S pc < length code)%nat -> nth_error code pc = Some (if fast then fast_line else generic_line) ->
  cuts os md pc = false -> unique_labels code = true ->
  (fast = true -> pop = 0 -> bytes v = bytes u) -> (if fast then
    SelectMixedWire.packet (Abi.fast_args args) zs entry (stack entry + 8) /\
    resume_suffix md os (S pc) /\ (forall st m, let next := resume_at l call m st in
      channel_window md os (lc_frame next) (lc_callers next) rc (channels_of dest) pop (S pc) /\ exists x, SelectDriver.site os md x next (S pc))
   else (length args <= 32)%nat /\ get_reg S64 RDX v = 8 * Z.of_nat (length args) /\
     SelectGenericSend.packet_at c R v 0 (buffer_args args) xs /\ placed_at code (S pc) lines /\
     (forall i, (S pc <= i < last)%nat -> cuts os md i = false) /\ channel_exit md os resume (lc_callers l) last) ->
  segment FileCall.owned result a hs ge lo (cuts os md)
    (rep os md (inv_at w md os a ge allow_locals (pending_names fast dest))) c false l pc v.
Proof.
  intros lo outer lf f pm args n fast code k entry symbol lines last resume R Reserve Source Program Ready Honest Reach Replay Outside Origin
    State Back (K & ro & arrays & Heap & Homes & [Active _] & Older & Slots & Lock) Control Objects LocalState Member Block At Suffix Plan Ctx
    Framed Depth Home Res Site Pin Row Promise Sig Given Types pop Width Room Base Hist Map SP Thread Bytes BP Regs Bound Line Open Unique Same Wire.
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Count).
  pose proof (object_tag _ _ _ _ _ _ _ _ _ Row) as Tag.
  assert (Match : fast = true -> compatible_result (fn_ret (callee b)) (Abi.result_ret (site_result call)) /\
    Semantics.same_words (map fst (fn_params (callee b))) (map arg_class args) = true).
  { unfold fast. rewrite Z.eqb_eq. intros <-. destruct Row as (_ & _ & _ & _ & _ & addr & generic & _ & _ & Match).
    destruct (Match _ _ _ _ _ Member Block At Width Tag Sig) as (_ & _ & _ & Ret & Params).
    exact (conj Ret Params). }
  assert (Values : exists ys, (if fast then indirect_call_conv (callee b) (site_result call) args xs =
    Some (Converted ys None) else ys = xs) /\ (fast = true -> SelectGenericRead.adapted R (fn_params (callee b)) ys zs)).
  { destruct fast; [|exists xs; split; easy]. destruct (Match eq_refl) as [Ret Params].
    destruct Row as (_ & _ & _ & _ & Allowed & _).
    destruct (SelectIndirectWords.fast_values _ _ _ _ _ _ _ _ _ _ Given Types Allowed Ret Params) as (ys & Eq & Sent).
    exists ys. auto. }
  destruct Values as (ys & Conversion & Sent).
  set (inner := mkFunctionCall symbol (callee b) ys (lc_mem l) entry).
  assert (Amount : (if fast then SelectRelease.packet_bytes inner else 0) = pop).
  { unfold pop. destruct fast; [|reflexivity]. exact (proj1 (SelectIndirectWords.matching_layout _ _ (proj2 (Match eq_refl)))). }
  assert (Even : pop mod 16 = 0).
  { unfold pop. destruct fast; [exact (proj1 (proj2 (proj2 (SelectMixedWire.wire_layout _))))|reflexivity]. }
  destruct (protect w md os a ge c l call b pl rc parent u ls K ro arrays v k symbol ys fast Program Ready Honest Reach
    (SelectFreeLocated.invocation _ _ _ _ Site) State LocalState Homes Member Suffix Plan Ctx Framed Depth Chain Count Heap Active Older Back Slots Lock
    ltac:(fold entry inner; rewrite Amount; exact Room) ltac:(fold entry inner; rewrite Amount; exact Even)
    Map ltac:(fold entry inner; rewrite Amount; exact SP) Thread Bytes BP Regs)
    as (Saved & Child & Pos & Align & Low & Back' & Prior & Free & Context & [thread Reg]
      & Typed & Apart & Meta & Away & Strict & Past & Rows & Pages & Frames & All & Live).
  fold entry in Saved,Child,Pos,Align,Low,Back',Prior,Free,Context,Reg,Typed,Meta,Away,Live.
  fold inner in Pos. pose proof (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given) as Args.
  destruct (chain_links _ _ _ _ _ _ Child) as (Head & NZ & _).
  assert (Nonzero : top entry <> 0) by (change (top_link entry entry <> 0); now rewrite Head).
  destruct (Bool.bool_dec (andb fast (is_free_name n)) true) as [Both|Other].
  { apply Bool.andb_true_iff in Both as [Fast Name]. specialize (Same Fast). specialize (Match Fast).
    rewrite Fast in Wire,Line |- *. destruct Wire as (Passed & Return & Window).
    destruct Row as (_ & _ & Row & _). rewrite Name in Row. destruct Row as (Eq & Fn & _ & _ & Library).
    rewrite Fn in Match. destruct Match as [Ret Kinds].
    assert (Params : [P] = map arg_class args).
    { apply SelectIndirectWords.kinds in Kinds. cbn [free_signature fn_params map fst] in Kinds.
      destruct (map arg_class args) as [|ty ts]; inversion Kinds as [|? ? ? ? Kind Tail]; subst.
      inversion Tail; subst. destruct ty; discriminate || reflexivity. }
    assert (Void : site_result call = CVoid).
    { destruct Ret as [Ret|[[Bad _]|[Bad _]]]; try discriminate. destruct (site_result call); easy. }
    rewrite Void in Res. destruct dest as [[[d|]|d]|p d|]; try discriminate.
    destruct (SelectFreeFast.packet _ _ _ _ _ _ _ _ v k Params Given Passed) as (p & src & -> & Kind & Data & Root).
    assert (Zero : pop = 0) by (unfold pop; rewrite Fast,Kind; reflexivity).
    specialize (Same Zero). rewrite Amount,Zero,Z.add_0_r in Pos. rewrite Zero,Z.add_0_r in SP. rewrite Zero in Window.
    assert (Conv : indirect_call_conv (free_signature n) (site_result call) args [WPtr p] = Some (Converted [WPtr p] None))
      by (rewrite Void,Kind; reflexivity).
    pose proof (retained_change _ _ _ _ _ v _ _ _ Ready Heap Map ltac:(intros x X; now rewrite Same,Map)) as HeapV.
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Limit & TLS).
    destruct (here _ _ _ _ _ _ _ _ State) as (y & z & A & B & Body).
    change (Abi.lower_function (Abi.module_symbols md) f = Some y) in A. rewrite Plan in A. injection A as <-.
    change (allocated_context (Abi.module_symbols md) f pl = Some z) in B. rewrite Ctx in B. injection B as <-.
    pose proof (body_frame _ _ _ _ _ Body) as Frame.
    assert (Offer : SelectFree.offered w c K (lc_mem l) ro arrays v p).
    { pose proof Saved as (_ & _ & [Above _] & _). fold outer in High,Low.
      split; [fold outer; lia|]. split; [rewrite SP,<- Pos,Z.add_mod,Align by lia; reflexivity|].
      split; [exact (eq_trans Thread TLS)|]. split.
      - unfold limit at 1. rewrite Same,Thread. exact (eq_trans (SelectInv.current_limit _ _ _ _ _ _ _ _ State) Limit).
      - split; [unfold reg64_at; rewrite BP,(proj1 Frame); fold outer; lia|].
        split; [rewrite <- Eq; unfold reg64_at; now rewrite Base|]. split; [exact Data|]. split.
        + refine (home_change w K K _ _ ro ro u v _ _ (Root K ro Active) eq_refl ltac:(auto) ltac:(auto) ltac:(auto) _).
          intros x X. now rewrite Same,Map.
        + split; [exact Hist|]. split; [apply (objects_at _ _ _ _ _ _ _ _ HeapV v eq_refl); intros; now split|].
          split; [exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ HeapV)))))|].
          split; [exact (protected_at _ _ _ _ _ _ _ _ HeapV)|]. split.
          * exact (space_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ HeapV)).
          * destruct (registered_entry _ _ _ Ready) as (_ & _ & Apart' & _). intros x X. exact (proj1 (Apart' x X)). }
    pose proof (SelectFreeFast.fast_step (result:=result) w md a ge c l call p pc v K ro arrays Ready Honest Library Site Args Eq Conv Offer) as Run.
    rewrite <- Open. refine (before_result a hs c ge lo (cuts os md) (rep os md (inv_at w md os a ge allow_locals [])) result [fast_line] pc l v _
      ltac:(repeat constructor) _ _ Run _).
    - intros [|[|i]] op E; try discriminate. injection E as <-. now rewrite Nat.add_0_r.
    - intros i I. cbn in I. replace i with pc by lia. exact Open.
    - intros dst here t i (-> & -> & Done) To. change (i = pc + 1)%nat in To. rewrite Nat.add_1_r in To. subst i.
      destruct Library as (_ & External & Linked & _).
      destruct (SelectFreeFast.resume (E:=OutsideStep) w md os a ge c l call p t k parent u v pl rc ls K ro arrays (S pc)
        Reserve Program Ready Reach Replay Outside Origin Control Objects LocalState Homes Site Void Args Name ltac:(fold n; now rewrite Eq) Conv (Linked p _)
        Plan Ctx Framed State Back Saved Pos Child (proj1 Context) Frames All Prior HeapV ltac:(unfold backed; now rewrite Map) Same SP
        (SelectMapLocal.same_words _ _ _ _ _ _ Same Map Slots) ltac:(now rewrite Same) Offer Done Return Window) as (next & Step & End).
      exists next. split; [now apply rt_step|]. destruct Return as (j & Y & InR & _).
      assert (Cut : cuts os md (S pc) = true).
      { apply existsb_exists. exists j. split; [exact Y|]. apply existsb_exists. exists (S pc). split; [now right|apply Nat.eqb_refl]. }
      rewrite Cut. now apply leaf. }
  assert (Ordinary : fast = true -> is_free_name n = false) by (destruct fast,(is_free_name n); easy).
  set (J := SelectCrossMap.live w K entry (lc_mem l)) in Live.
  assert (Packet : SelectMixed.mixed rc parent u (view pm (lf_store lf)) (home_lower w J (lc_mem l) ro u) args xs zs).
  { clear -Given Live. induction Given; [constructor|now apply SelectMixed.scalar|]. apply SelectMixed.pointer; auto. }
  assert (Input : if fast then same_words (map fst (fn_params (callee b))) (map arg_class args) = true /\
    SelectGenericRead.adapted (home_lower w J (lc_mem l) ro u) (fn_params (callee b)) ys zs /\
    SelectMixedWire.packet (Abi.fast_args args) zs entry (stack entry + 8) /\ stack entry + 8 + SelectRelease.packet_bytes inner <= stack outer
    else (length args <= 32)%nat /\ get_reg S64 RDX v = 8 * Z.of_nat (length args) /\
      SelectGenericSend.packet_at c (home_lower w J (lc_mem l) ro u) v 0 (buffer_args args) ys).
  { destruct fast.
    - split; [exact (proj2 (Match eq_refl))|]. split.
      2: { split; [exact (proj1 Wire)|]. pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High.
           pose proof Saved as (_ & _ & _ & _ & Slots' & _).
           pose proof (area _ _ _ _ _ _ _ _ State _ _ Plan Ctx) as Area.
           destruct (SelectReturn.exit_link _ _ _ Area Framed) as (_ & d & D & _).
           specialize (Slots' _ (or_introl (ex_intro _ KThread (ex_intro _ d (conj D eq_refl))))).
           fold inner in Pos. unfold at_slot in Slots'. unfold outer. lia. }
      specialize (Sent eq_refl). clear -Sent Live.
      induction Sent; constructor; auto.
    - subst ys. destruct Wire as (Len & Size & Send & _).
    split; [exact Len|]. split; [exact Size|]. exact (relocate _ _ _ _ _ _ _ R (fun lw cap H => H J ro Live) _ _ _ Send). }
  destruct (admit_indirect w md ge a c l call b pc (frame_link rc parent::ls) K ro arrays v symbol ys thread _
    rc parent u _ zs fast Program Ready Reach Replay Bound Line (ex_intro _ xs Packet) Input Child Low Align Back' Prior Free Context Reg Typed Apart Meta Strict Past Rows Pages)
    as [Entered Registered].
  assert (Nonnegative : 0 <= stack entry) by (apply (proj1 (get_reg_range S64 RSP entry))).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Child)) as High.
  pose proof Saved as (_ & _ & [Above _] & _). pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as OlderHigh.
  pose proof (outside_step (result:=result) w md a ge c l call xs ys b tag adapter base sig pc v f block q
    (import_context md c l call b k entry (frame_link rc parent::ls) K ro arrays) thread _ Conversion Honest Pin Row Promise Site
    Ordinary ltac:(rewrite Res; destruct dest as [[[d|]|d]|p d|]; contradiction || discriminate) eq_refl Nonzero
    Hist Member Block At Width Sig Base Args ltac:(lia) ltac:(lia) Entered Registered) as Run.
  set (after := rep os md (inv_at w md os a ge allow_locals (pending_names fast dest))).
  set (line := if fast then fast_line else generic_line) in *.
  rewrite <- Open. refine (before_result a hs c ge lo (cuts os md) after result [line] pc l v _
    ltac:(destruct fast; repeat constructor) _ _ Run _).
  - intros [|[|i]] op Eq; try discriminate. injection Eq as <-. now rewrite Nat.add_0_r.
  - intros i I. cbn in I. replace i with pc by lia. exact Open.
  - intros dst here t i (-> & -> & o & m & Delivery & Safe) To. change (i = pc + 1)%nat in To. rewrite Nat.add_1_r in To. subst i.
    assert (Stacks : forall d e, object_region d (m_regions (lc_mem l)) = Some (mkRegion d e Stack Memory.Live) ->
      object_region d (m_regions m) = Some (mkRegion d e Stack Memory.Live)).
    { intros d e F. fold n in Safe. destruct (is_free_name n).
      - destruct Safe as [(_ & _ & (p & words & _ & _ & Freed) & _) _].
        destruct (SelectFreeHeap.region_after _ _ _ _ _ Freed F) as [AtD|[Bad _]]; [exact AtD|discriminate].
      - assert (Ok : regions_ok (lc_mem l)) by exact (conj (proj1 Replay) (proj1 (proj2 Replay))).
        pose proof (proj2 Safe Ok) as Boundary.
        apply (proj1 (LinkedIR.lifetimes call (lc_mem l) _ m Boundary) d _ F). left. discriminate. }
    assert (KeepRows : allow_locals = true -> (forall J, keeps_rows J (lc_mem l) m) /\
      forall locals, SelectBank.spare w c locals (lc_mem l) -> SelectBank.spare w c locals m).
    { intro On. fold n in Safe. destruct (is_free_name n) eqn:Name.
      - destruct Safe as [(_ & _ & (p & words & _ & _ & Freed) & _) _].
        split; [exact (fun J => SelectLibraryLocals.free_rows _ _ _ _ J Freed)|].
        intros locals Bank. exact (SelectBank.free_spare _ _ _ _ _ Bank (Runtime.free_res_lifetime _ _ _ _ Freed)).
      - destruct (Source On eq_refl) as [Sources Effect]. specialize (Effect _ _ (proj1 Safe)).
        split; [exact (fun J => SelectLibraryLocals.outside_rows _ _ _ _ _ _ J Sources (conj (proj1 Replay) (proj1 (proj2 Replay))) Effect)|].
        intros locals Bank H Stable low len Start N Space. exact (SelectBank.library_reserved _ _ _ _ _ _ _ _ _ _
          Effect (Z.le_trans _ _ _ H Start) (Bank H Stable low len Start N Space)). }
    assert (RowsStay : forall i, saved_row (lc_callers l) i -> keeps_rows K (lc_mem l) m).
    { intros i (j & frame & pd & x & len & Found & InDecl & _). destruct allow_locals; [exact (proj1 (KeepRows eq_refl) K)|].
      destruct Reserve as [Empty _]. apply nth_error_In in Found. apply Forall_forall with (x:=(frame,pd)) in Empty; [|exact Found].
      change (In (x,len) (local_objects (lf_fn (fst (frame,pd))))) in InDecl. rewrite (proj1 Empty) in InDecl. contradiction. }
    assert (HereRows : local_objects f <> [] -> SelectLibraryLocals.scoped (waiting_calls l call) (lc_mem l) m).
    { intro Has. destruct allow_locals; [|contradiction (Has (Objects eq_refl))].
      exact (SelectLibraryLocals.scope_rows _ (plain (fun _ => False)) _ _ (fun _ _ h => h) (fun _ _ => proj1 (KeepRows eq_refl) _)). }
    assert (Pending : local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest call) <> [] ->
      forall low z, fst (local_space w) <= low -> SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) z ->
        SelectLocalSpace.room (low,snd (local_space w)) m z).
    { intros Has _ low z Start. fold n in Safe. destruct (is_free_name n).
      - destruct Safe as [(_ & _ & (p & words & _ & _ & Freed) & _) _].
        exact (SelectFreeFast.free_room _ _ _ _ _ _ Freed).
      - destruct allow_locals; [|contradiction (Has (Objects eq_refl))].
        refine (SelectLibraryRoom.pending_room _ _ _ _ _ _ _ _ _ _ _ _ Ready Member Has _
          (proj2 (Source eq_refl eq_refl) _ _ (proj1 Safe)) Start).
        apply existsb_exists. exists (IFunc f). split; [exact Member|].
        apply existsb_exists. exists block. split; [exact Block|].
        apply existsb_exists. eexists. split; [exact At|reflexivity]. }
    pose proof (proj1 (SelectLibraryLocals.older_rows _ _ _ _ _ _ _ _ _ _ _ (proj1 Frames) (proj1 (proj2 Frames)))) as Hidden.
    destruct (restore_with_room w md os a c l call b ys o m parent u pl rc ls K ro arrays k entry symbol t fast Ready Plan Ctx Framed
      State Back Saved Pos Child Prior Away Frames (SelectFreeLocated.invocation _ _ _ _ Site) LocalState HereRows Pending
      (SelectLibraryLocals.scope_rows _ K _ _ (fun i H => proj1 (Hidden i H)) RowsStay) Context Delivery Stacks)
      as (Current & Map' & Old & K' & ro' & arrays' & Waiting & Trace & Restored & World & Scan & Free' & Space & Words).
    assert (RestoredSpace : balance w allow_locals c (lc_frame l) (lc_callers l) m).
    { unfold balance in *. destruct allow_locals; [exact (proj2 (KeepRows eq_refl) _ Reserve)|].
      destruct Reserve as [Empty Bank]. split; [exact Empty|]. rewrite (proj1 (proj2 Control) (Objects eq_refl)) in Bank.
      exact (SelectBank.resume _ _ _ _ (SelectBank.chain _ _ _ _ (SelectBank.refund w c [] _ _ Bank eq_refl) Space)). }
    unfold after. fold fast n in Safe. destruct fast.
    + rewrite (Ordinary eq_refl) in Safe.
      assert (OpenSite : open_site ge (config_of lo l) call).
      { right. apply ordinary_site. exact (conj Site (Ordinary eq_refl)). }
      destruct Wire as (_ & Return & Window). destruct Words as [Words Root].
      assert (FastRegs : FileCall.registers K' ro' m (fn_ret (callee b)) k t o).
      { unfold FileCall.returned_words in Words. cbn [call_function] in Words.
        destruct (proj1 (Match eq_refl)) as [Eq|[[Eq _]|[Eq _]]]; rewrite Eq in Words |- *; try exact Words.
        destruct (site_result call); exact Words. }
      pose proof (read_fast K' ro' m _ _ k t o (proj1 (Match eq_refl)) FastRegs) as Read.
      assert (Ty : Abi.result_ret (site_result call) = type_of rc dest) by (rewrite Res; destruct dest as [[[d|]|d]|p d|]; reflexivity).
      rewrite Ty in Read.
      assert (Keep : forall p, observed (site_result call) o = Ret (WPtr p) -> home_lower w K' m ro' t (get_reg S64 RCX t) (ptr_cap p)).
      { intros p E. assert (o = Ret (WPtr p)).
        { destruct (site_result call) as [|d ty|]; try exact E. destruct ty; try exact E.
          destruct o as [[x| |]| | | | | | | |]; exact E || discriminate. }
        subst o. exact Root. }
      fold inner in Current. rewrite Amount in Current.
      destruct (resume_fast w md os a ge c l call xs (observed (site_result call) o) m t entry parent pl rc ls K' ro' arrays' dest k (S pc) pop RestoredSpace Program Ready
        Reach Replay Outside Origin Control Restored OpenSite Args Safe Plan Ctx Framed Home Res Room Current Map' Old Waiting
        Trace World Scan Free' (linked_origins _ _ Honest) Read Keep Return (fun st => Window st m)) as (next & Step & Done).
      exists next. split; [now apply rt_step|]. destruct Return as (y & Y & InR & _).
      assert (Cut : cuts os md (S pc) = true).
      { apply existsb_exists. exists y. split; [exact Y|]. apply existsb_exists. exists (S pc). split; [now right|apply Nat.eqb_refl]. }
      rewrite Cut. now apply leaf.
    + destruct Wire as (_ & _ & _ & Here & Inside & Exit). destruct Words as [body Words].
      exists l. split; [apply rt_refl|].
      refine (resume_generic w md os a ge hs c l call xs o m t entry parent pl rc ls K' ro' arrays' dest _ body (S pc) exc retok finish
        (rep os md (inv w md os a ge allow_locals)) Program Ready Reach Replay Control Restored Site Args Safe Plan Ctx Framed Home Res (Current (fun _ => false))
        Map' Old Waiting Trace World (linked_origins _ _ Honest) Scan Free' _ Words Unique Here Inside _).
      * exact (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))).
      * intros st z next Path History Frame Mapped Active' [Resumed LocalNext]. apply finish_channel; [exact Exit|].
        intros j Start. constructor; try assumption. apply running; eauto.
Qed.

From Backend Require Import SelectGenericSetup SelectGenericCaller SelectIndirectSetup SelectFastCall.
Local Open Scope list_scope.

Lemma saved_packet rc s u e R args xs zs : SelectIndirectWords.supported args ->
  SelectMixed.mixed rc s u e R args xs zs -> packed rc s u e R (buffer_args args) xs zs.
Proof.
  intros Types Given. eapply SelectLibraryRun.buffered; [|exact Given].
  apply forallb_forall. intros [k v] Member. apply Forall_forall with (x:=Arg k v) in Types; [|exact Member].
  destruct k; simpl in *; intuition discriminate.
Qed.

(** The tag comparison chooses where to put the arguments. It also
    determines where execution resumes. Only the fast entry returns
    before the caller has copied the result. *)
Theorem send_import {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result) {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge hs c l call b tag adapter base sig pc block q
    parent u pl rc dest xs zs exc retok finish off :
  let lo := layout_of md in let lf := lc_frame l in let f := lf_fn lf in
  let pm := lo_place lo f in let args := site_args call in let n := site_name call in let fast := sig =? tag in
  let code := output_lines os in let lines := copy_lines rc dest exc retok finish in
  let resume := resume_frame_at call lf (lf_store lf) in
  let R := fun lw cap => forall K ro, active_demands w md c l u K ro -> home_lower w K (lc_mem l) ro u lw cap in
  amd64_reaches a c pc u ->
  balance w allow_locals c (lc_frame l) (lc_callers l) (lc_mem l) ->
  (allow_locals = true -> is_free_name n = false -> InitialCaps.sources_ok ge xs (lc_mem l) /\
    (forall o m, OutsideStep ge call xs (lc_mem l) o m -> E_safe ge call xs (lc_mem l) o m)) ->
  program_ok md ge -> ready w md c -> honest w rt -> open_reached LinkedIR.E_boundary md ge c l -> open_replay LinkedIR.E_boundary md ge c l ->
  returns_outside a c /\ sites_for w md c a -> (exists start, label_pc code (call_label c) = Some start) ->
  active_frame w md os a c parent l u -> backed c u -> resident w md c l u -> frame_ready l -> (allow_locals = false -> local_objects f = []) ->
  SelectLocalState.live w md c l u ->
  In (IFunc f) md -> In block (fn_blocks f) -> In (RawCall (site_result call) (Tmp q) args) (b_insts block) ->
  SelectSuspended.call_suffix resume -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  allocated_context (Abi.module_symbols md) f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  dynamic_home pm rc dest -> site_result call = binding_of rc dest -> indirect_site ge (config_of lo l) call ->
  function_lower w n = Some base -> indirect_row w md a ge n base b tag adapter -> promise OutsideStep w md a ge n base b tag adapter ->
  Abi.call_signature (site_result call) args = Some sig -> SelectMixed.mixed rc parent u (view pm (lf_store lf)) R args xs zs ->
  SelectIndirectWords.supported args ->
  (length args <= 32)%nat -> 0 <= SelectReservation.reservation (Abi.fast_args args) <= stack_slack - 16 ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents parent u off = base ->
  wrap S64 base = base -> unique_labels code = true ->
  (if fast then let packet := fast_send rc (Abi.fast_args args) in let ret := (pc + length packet)%nat in
    placed_at code pc packet /\ (forall i, (pc < i < ret)%nat -> cuts os md i = false) /\ (ret < length code)%nat /\
    resume_suffix md os ret /\ (forall st m, let next := resume_at l call m st in
      channel_window md os (lc_frame next) (lc_callers next) rc (channels_of dest) (SelectReservation.reservation (Abi.fast_args args)) ret /\
      exists x, SelectDriver.site os md x next ret)
   else let ret := S (pc + length (setup rc args)) in let last := (ret + length lines)%nat in
     (length args <= 32)%nat /\ placed_at code pc (setup rc args ++ [generic_line]) /\
     (ret < length code)%nat /\ placed_at code ret lines /\
     (forall i, (pc <= i < last)%nat -> cuts os md i = false) /\ channel_exit md os resume (lc_callers l) last) ->
  segment FileCall.owned result a hs ge lo (cuts os md)
    (rep os md (inv_at w md os a ge allow_locals (pending_names fast dest))) c false l pc u.
Proof.
  intros lo lf f pm args n fast code lines resume R Machine Reserve Source Program Ready Honest Reach Replay Outside Origin State Back Roots Control Objects LocalState
    Member Block At Suffix Plan Ctx Framed Depth Home Res Site Pin Row Promise Sig Given Types Fits Room Aux Range Word Small Unique Wire.
  pose proof (fun j v => run_import (result:=result) w md os a ge hs c l call b tag adapter base sig j v block q parent u pl rc dest xs zs exc retok finish
    Reserve Source Program Ready Honest Reach Replay Outside Origin State Back Roots Control Objects LocalState Member Block At Suffix Plan Ctx Framed Depth Home Res
    Site Pin Row Promise Sig Given Types Fits) as Run.
  fold fast in Run. destruct fast.
  - destruct Wire as (Here & Inside & Bound & Return & Window).
    refine (fast_segment LocalExit w md os a ge hs c parent u l pc pl rc off base _ R args xs zs _ Ready Back Roots State Plan Ctx Framed
      Aux Range Word Given Room Here Inside _).
    intros j v t End Hist (_ & Mapped & BP & Regs) SP Bytes Same Packet Line Open.
    refine (Run j t Room _ Hist Mapped SP _ Bytes BP _ _ Line Open Unique (fun _ => Same) _).
    + unfold t,prepare_fast. rewrite get_set_reg_same by reflexivity. exact Small.
    + change (get_reg S64 RDI (set_reg S64 RDI (tls parent) v) = tls parent).
      rewrite get_set_reg_same by easy. apply wrap_wrap.
    + intros r _. destruct r; apply Regs.
    + now rewrite End.
    + rewrite End. split; [apply Packet|now split].
  - destruct Wire as (Size & Here & Bound & There & Inside & Exit).
    refine (setup_segment LocalExit w md os a ge hs c parent u l pc pl rc off base _ R args xs zs _ Ready Back Roots State Plan Ctx Framed
      Aux Range Word Small (saved_packet _ _ _ _ _ _ _ _ Types Given) Size Here ltac:(intros; apply Inside; lia) Machine _).
    intros v _ (Map & Thread & Base & Count & Bytes & Regs) Packet _ Hist Line.
    refine (Run _ v ltac:(unfold stack_slack; lia) Base Hist Map _ Thread Bytes _ _ Bound Line _ Unique ltac:(discriminate) _).
    + rewrite Z.add_0_r. apply Regs. now left.
    + apply Regs. right. now left.
    + intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]; apply Regs; cbn; auto 8.
    + apply Inside. lia.
    + split; [exact Size|]. split; [exact Count|]. split; [exact Packet|]. split; [exact There|].
      split; [intros; apply Inside; unfold lines; lia|exact Exit].
Qed.
End CallerMode.
