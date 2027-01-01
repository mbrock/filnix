(** A return either finishes the public call or restores a suspended
    caller. The caller’s saved destination determines how the machine
    delivers the result, even when an adapter changes its type. *)
From Backend Require BufferedEndLocals BufferedBothExit BufferedPlainExit BufferedPairExit BufferedNested BufferedResume.
From Backend Require BufferedInvoke BufferedEntryFunction BufferedLoan BufferedPins BufferedLet BufferedScan BufferedBase BufferedSegment BufferedAdvance FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit Regs Fuse Amd64Word Amd64Memory Amd64Machine Amd64AllocatedHome
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard Amd64Labels
  Amd64AuditInterface Amd64AuditOperand Amd64AuditWorld Amd64AuditCompiler Amd64Survives Amd64StaticUsesLines
  Amd64Compiled Amd64File Amd64EmitSetup Amd64FlightAdd Amd64AuditDecode Located LocatedAllocation LocatedTyped Gimso SelectRep SelectFile
  SelectLayout SelectEdges SelectFragment SelectCopy SelectMoves SelectJump SelectReturn SelectEntry SelectDriver SelectInv SelectWindows.
From Backend Require Import SelectTrack SelectRouting SelectImportLane SelectHomes.
From Backend Require SelectMapLocal SelectAuxRow SelectRetained SelectRuntime SelectThunkFinish SelectNumericReturn SelectPointerLane SelectResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectFamilies SelectLiveness.
From Backend Require RootOuter RootReturn RootEndLocals RootSaved RootCarry RootScan RootResume RootNested
  RootBothExit RootPlainExit RootPairExit RootDelivery PacketRoot AdapterCases BufferEntry ProviderDelivery ImageOrigin.
Section Dispatch.
Context {how : BufferedOrigin.binding}.
Context (E0 : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a).
Let lo := layout_of md.

(** The first cut after a return can fall between two result moves.
    We keep the same public call and record the move still to come. *)
Theorem handle c root x l pc u : lc_callers l <> [] ->
  BufferedOrigin.buffered c = true -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true -> SelectRuntime.origin_links w rt ->
  site os md x l pc -> item_start os md pc -> BufferedInvoke.indexed (how:=how) w md os a ge root E0 route c l pc u ->
  fam_return x = true -> stays_on route (emitted x) ->
  run_by route (OutsideStep:=E0) BufferEntry.owned (BufferedBase.result E0 w ge) ge lo (cuts os md)
    (BufferedBase.either w md os a how E0 ge route c) c false l pc u.
Proof.
  intros NonemptyStack Test Built Unique Origins Site AtStart Now Ok Stay.
  destruct Site as (X & Fn & List & Match).
  pose proof (proj1 Now) as [Facts _ _ Program Path _ Map Anchor _ Phase Roots LiveState Bank].
  pose proof Program as (V & Plain & Keep & Env).
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Test Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (BufferedBase.private_root _ _ _ _ Setup) as (_ & _ & Thread & BaseLimit & Head & _).
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct AtStart as (y & Y & Eq). rewrite Eq in Suffix. now elim (fresh_cut md os Built y Y). }
  destruct (exit_spec x Ok) as (n & eb & q & Act & Jump & Form).
  unfold matches in Match. rewrite Act in Match.
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control State _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct Control as (Doom & Locals & Negative & _). destruct State as [base [State _ Areas Slots [ls [Chain Count]] Links Cont _ Limit _]].
    destruct (item_facts _ _ X) as (_ & _ & P & R & _). rewrite Fn in Areas,Slots,Cont.
    pose proof (Areas _ _ P R) as Area.
    assert (Slot : forall n k d, In (n,k) (pm_temps (placement_of x)) -> pm_home (placement_of x) n = HSlot d ->
      slot_ok (context x) base u d).
    { intros t k d InT Home. exact (Slots _ _ t k d P R InT (or_introl (eq_sym Home))). }
    destruct l as [[f st locals doom pt] cs m fuel].
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as (-> & b & pre & post & B & E & Aligned & Prefix & Empty & Point).
    injection Point as -> -> ->.
    pose proof Aligned as (Name & _ & _ & Body & _ & End & Groups).
    unfold ending in End. rewrite Jump in End. destruct End as [J Tail].
    apply Forall_app in Groups as [_ Groups]. apply intervals_cover in Groups. rewrite Empty in Groups.
    assert (Erased : prepared_insts (flat_map source post ++ residual b (pre ++ post)) = []).
    { unfold prepared_insts in *. rewrite flat_map_app,Tail,app_nil_r. inversion Groups. reflexivity. }
    pose proof (executing os (index x) (fn x) (lowered x) (context x) n b eb (pre ++ post) [] B E) as Pos.
    rewrite app_nil_r in Pos. specialize (Pos Aligned). cbn [flat_map app] in Pos.
    unfold group_lines,jump_lines in Pos. rewrite <- Body,Jump,length_app in Pos.
    cbn [List.length] in Pos. rewrite Nat.add_succ_r in Pos.
    assert (Here : placed_at (output_lines os) (start os x) (emitted x)).
    { unfold start,emitted. rewrite Act,Jump, <- Name. exact (position_lines _ _ _ _ _ List _ _ _ Pos). }
    set (xs := flat_map source post ++ residual b (pre ++ post)) in *.
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) xs [] (b_jump b) m fuel Erased) as ReturnPath.
    rewrite app_nil_r in ReturnPath. pose proof (local_run _ _ _ _ _ ReturnPath) as Skip.
    apply orb_true_iff in Form.
    assert (Code : emitted x = rejump_lines (context x) (b_label b) None (EJumpPlain q)).
    { unfold emitted. rewrite Act,Jump, <- Name. destruct Form as [Form|Wide].
      2: { destruct (wide_jump [] true true _ _ _ _ _ J Wide) as [(half & src & -> & _)|[(v & z & k & h & [->|[-> _]] & _)|(front & half & src & z & -> & _)]]; reflexivity. }
      destruct (exit_jump _ _ _ _ _ J Form)
        as [[-> _]|[(src & -> & _)|(half & src & -> & _)]]; reflexivity. }
    assert (Lines : resumes os md x = [] /\ emitted x <> []).
    { unfold resumes. rewrite Code.
      destruct Form as [Form|Wide].
      2: { destruct (wide_jump [] true true _ _ _ _ _ J Wide) as [(half & src & -> & _)|[(v & z & k & h & Q & _ & _ & K & H & _)|(front & half & src & z & -> & _)]].
           - unfold rejump_lines,rpjump_lines. destruct (return_move md os (context x) src (if half then Single else Double) "a" half
               ltac:(destruct half; reflexivity)) as (i & Load & No).
             destruct half; cbn [rret_value]; rewrite Load; cbn [app numbered]; rewrite No; split;
               try discriminate; apply (exit_lines md os _ (S (S (start os x)))).
           - rewrite (numeric_code _ _ _ _ _ _ _ K H Q),SelectNumericReturn.emitted by assumption.
             apply (numeric_lines md os); [exact K|]. intro i. exact (proj1 (numeric_lines md os _ _ _ _ _ _ H (exit_lines md os _) i)).
           - rewrite SelectPointerLane.emitted. destruct front.
             + apply (pointer_lines md os). intro i. exact (proj1 (numeric_lines md os _ (SelectPointerLane.kind half) _ _ _ _ ltac:(destruct half; reflexivity) (exit_lines md os _) i)).
             + apply (numeric_lines md os); [destruct half; reflexivity|]. intro i. exact (proj1 (pointer_lines md os _ _ _ (exit_lines md os _) i)). }
      unfold rejump_lines,rpjump_lines.
      destruct (exit_jump _ _ _ _ _ J Form) as [[-> _]|[(src & -> & _ & _ & Input)|(half & src & -> & _ & _ & Input)]].
      - split; [apply exit_lines|intro Bad; apply app_eq_nil in Bad as [_ Bad]; discriminate].
      - destruct src as [v|z|]; [| |discriminate].
        + cbn [rret_value rload class_half]. unfold rlower_load,lower_load,slot_load,with_slot.
          destruct (nm_find _ _); repeat match goal with |- context [slot ?cx ?key] => destruct (slot cx key) end;
            split; try discriminate; apply (exit_lines md os _ (S (S (start os x)))).
        + cbn [rret_value rload class_half]. unfold load_const_reg.
          repeat match goal with |- context [if ?t then _ else _] => destruct t end; split;
            try discriminate; apply (exit_lines md os _ (S (S (start os x)))).
      - destruct src as [v|z|]; [| |destruct half; discriminate].
        + destruct half; cbn [rret_value rload class_half]; unfold with_slot; destruct (nm_find _ _);
            try destruct (slot _ _); split;
            try discriminate; apply (exit_lines md os _ (S (start os x))).
        + destruct half; cbn [rret_value rload class_half]; unfold load_const_reg;
            repeat match goal with |- context [if ?t then _ else _] => destruct t end; split;
            try discriminate; apply (exit_lines md os _ (S (start os x))). }
    destruct cs as [|[lf pd] cs]; [now elim NonemptyStack|].
    {
         assert (Refund : forall after, invalidate_locals locals m = Some after -> balance w true c lf cs after).
         { intros after Pop. unfold balance in *. exact (SelectBank.pop_spare w c locals _ m after Bank Pop). }
         assert (Free : variadic_func (fn x) = false -> SelectLocalState.local_return (fn_ret (fn x)) = false -> locals = []).
         { intros Fixed Other. apply Locals. destruct (local_objects (fn x)) eqn:Eq; [reflexivity|].
           exfalso. specialize (LiveState ltac:(change (local_objects (fn x) <> []); rewrite Eq; discriminate)).
           destruct (proj1 LiveState ltac:(discriminate)) as [Var|[Kind _]]; cbn [lc_frame lf_fn] in *; congruence. }
         destruct Roots as (K & ro & arrays & Kept & [Out _] & [Cells _] & Parents & (Pages & Scan & Aux) & Released).
         pose proof (straight md os Built _ _ X eq_refl (proj1 Lines)) as Interior. rewrite Code in Here,Interior,Lines,Stay.
         assert (Older0 : SelectRetained.suspended_demands w md root (at_inst (fn x) st locals ((lf,pd)::cs) (b_label b) xs (b_jump b) m fuel) u K ro).
         { change (SelectRetained.suspended_demands w md c (at_inst (fn x) st locals ((lf,pd)::cs) (b_label b) xs (b_jump b) m fuel) u K ro) in Parents.
           unfold SelectRetained.suspended_demands in *. cbn zeta in Parents |- *. unfold top_link in Head,Parents |- *. now rewrite Thread,Head. }
         pose proof (SelectRetained.waiting_at w md root _ u K ro _ ls Chain State Count Older0) as Waiting.
         pose proof State as (pl & ctx & Plan & Ctx & Body0). cbn [lc_frame lf_fn] in Plan,Ctx.
         rewrite P in Plan. injection Plan as <-. rewrite R in Ctx. injection Ctx as <-.
         assert (SavedMap : SelectMapLocal.return_map w K m (call_machine c) base u).
         { destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & Lim & TLS).
           rewrite Thread in TLS. rewrite BaseLimit in Lim.
           pose proof (body_frame _ _ _ _ _ Body0) as Frame.
           assert (NZ : rc_framed (context x) = true -> frame_link (context x) base <> 0).
           { intro Framed. pose proof (proj1 (exit_link _ _ _ Area Framed)). pose proof (exit_low _ _ _ Area).
             unfold frame_link,at_slot. lia. }
           split; [exact Pages|]. split; [exact TLS|]. split; [split|].
           - rewrite TLS. refine (proj1 (BufferedScan.suspended_shape w md rt root c _ _ _ _ (stack base+8) V Setup Origins Map
               (SelectRetained.links_held _ _ _ _ _ _ _ _ (SelectRetained.outside_at _ _ _ _ _ _ _ _ Kept)) Pages
               (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Kept) Chain Count _ _)).
             all: pose proof (BufferedBase.limits _ _ _ Ready) as (_ & Sep & _); unfold SelectMap.thread_reserve.
             all: pose proof (exit_limit _ _ _ Area); pose proof (exit_nonneg _ _ _ Area); unfold at_slot,stack_slack in *; lia.
           - refine (proj2 (proj1 (SelectMapLocal.frame_words w K m (call_machine c) base u u (context x)
               TLS Frame eq_refl NZ) Scan)).
           - exact (proj2 (proj1 (SelectAuxRow.frame_arrays _ _ _ _ _ _ _ _ TLS Frame eq_refl NZ) Aux)). }
         destruct Cont as [Direct|Adapter].
         2: { apply (register_cases w md os a true true _ _ _ _ _ J Form) in Adapter.
              assert (Only : wide_exit x q = true -> fn_ret (fn x) = RClass Double).
              { intro Wide. destruct Adapter as [Adapter|[Thunk|Promoted]].
                   2: { destruct Thunk as (inner & caller & d & resume & parent & before & ls' & entry' & mid & outgoing & alloc & pop & _ & _ & _ & _ & Return & _).
                        cbn [lc_frame lf_fn] in Return. unfold wide_exit in Wide. rewrite Return in Wide.
                        destruct d as [[dest|]|]; cbn [SelectResult.result_type SelectCall.destination_type] in Wide;
                          try destruct (temp_is_w _ _); destruct q; repeat match goal with
                          | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
                   1: destruct Adapter as (_ & inner & caller & d & resume & parent & before & ls' & _ & _ & _ & _ & _ & _ & Window & _);
                      unfold adapter_window in Window.
                   2: destruct Promoted as (inner & caller & d & resume & parent & before & ls' & _ & _ & _ & _ & _ & _ & _ & Window & _);
                      unfold promoted_window in Window.
                   all: destruct (Abi.generic_result _) in Window.
                   1: { destruct Window as (_ & _ & res & done & retok & exc & finish & last & _ & _ & Kind & _).
                        cbn [lc_frame lf_fn] in Kind. destruct Kind as [Ty|[Ty|[Ty|[Ty|[Ty|[]]]]]]; [ | | | |now symmetry];
                          unfold wide_exit in Wide; rewrite <- Ty in Wide; destruct q; repeat match goal with
                          | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
                   all: destruct Window as (res & done & retok & exc & finish & last & _ & _ & Kind & _);
                   cbn [lc_frame lf_fn] in Kind; unfold wide_exit in Wide;
                   destruct Kind as [Ty|[Ty|[Ty|[Ty|[]]]]]; rewrite <- Ty in Wide;
                     destruct q; repeat match goal with
                     | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
              destruct (BufferedEndLocals.end_locals w md ge c (fn x) st locals ((lf,pd)::cs) (b_label b) xs (b_jump b) m fuel u _ _ K
                Program Ready Path P R Locals LiveState Out) as [[_ HiddenRows] Release].
              destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept)) as (after & Pop & History & Gone).
              refine (BufferedNested.nested E0 w md os a ge route c root base _ u (fn x) st locals after (b_label b) (b_jump b) xs lf pd cs m fuel
                (context x) ls q K ro arrays Stay Unique Test Now ReturnPath Pop Gone (HiddenRows after Pop) History (Refund after Pop)
                Kept Waiting Origins SavedMap Released Chain Links Limit Negative (body_frame _ _ _ _ _ Body0) Area _ _ (proj2 Lines) Here Interior).
              { destruct Adapter as [[_ Adapter]|Other]; [now left|now right]. }
              destruct Form as [Form|Wide].
              2: { specialize (Only Wide).
                   destruct (wide_jump [] true true _ _ _ _ _ J Wide) as [(half & src & Q & Ret & Sig & Input)|[(v & z & k & h & _ & _ & Sig & _)|(front & half & src & z & _ & _ & Sig & _)]]; try congruence.
                   destruct half; [congruence|]. rewrite Ret in Skip,Path |- *.
                   pose proof Path as (t & init & first & Neg & Start & Reach).
                   destruct (scalar_at md x base st locals _ (b_label b) [] (JRet src) m fuel u false Double src eq_refl X Input
                     (fun n off _ => Slot n _ off) ltac:(intros nm ->; now left) State
                     (BufferedLet.typed w md ge c _ how Program Facts (ex_intro _ t (ex_intro _ init (ex_intro _ first
                       (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [z Value].
                   right. right. left. exists src,z. exact (conj Q (conj eq_refl (conj Only Value))). }
              destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
              - left. split; [reflexivity|]. split; [exact Void|]. unfold exit_ok in Form. destruct (fn_ret (fn x)); discriminate || reflexivity.
              - rewrite Ret in Path,ReturnPath,Cells |- *.
                destruct (BufferedEndLocals.follow _ _ _ _ _ _ K m ro u V Plain Keep Env Ready Path ReturnPath Cells) as (_ & Live & Current).
                destruct (pair_at w md true true x base st locals _ (b_label b) [] (JRet src) m fuel u src X Input State
                  (BufferedLet.typed w md ge c _ how Program Facts Live) ltac:(intros nm ->; now left)) as (addr & lw & cap & Pair & Value & _ & Root).
                right. left. exists src,addr,lw,cap. exact (conj eq_refl (conj eq_refl (conj RetType (conj Pair (conj (Value ge) (Root K ro Current)))))).
              - rewrite Ret in Skip,Path |- *. pose proof Path as (t & init & first & Neg & Start & Reach).
                destruct (integer_at md x base st locals _ (b_label b) [] (JRet src) m fuel u half src X Input Slot
                  ltac:(intros v ->; now left) State (BufferedLet.typed w md ge c _ how Program Facts (ex_intro _ t (ex_intro _ init (ex_intro _ first
                    (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [z Value].
                right. right. right. exists half,src,z. exact (conj eq_refl (conj eq_refl (conj RetType Value))). }
         destruct Direct as (inner & caller & d & resume & Eq & Borrow & Apart & Pending & Return & Saved & Fixed & _ &
           parent & before & rest & Suspended & Framed & NZ & Back & Normal & EmptyLocals & Old).
         specialize (Free Fixed). pose proof (proj1 (proj1 EmptyLocals)) as Names.
         pose proof (BufferedResume.public_saved _ _ _ a _ _ _ _ _ Setup Anchor EmptyLocals) as PublicSaved.
         cbn [lc_frame lf_fn] in Return. subst base pd.
         destruct d as [d|p d|d e].
         3: { destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try discriminate.
              change (fn_ret (fn x) = RTuple [L;L]) in Return.
              specialize (Free ltac:(now rewrite Return)). subst locals.
              pose proof (Refund m eq_refl) as ReturnedSpace.
              destruct Form as [Form|Wide].
              { destruct (exit_jump _ _ _ _ _ J Form) as [[Q _]|[(src & _ & _ & Ty & _)|(half & src & _ & _ & Ty & _)]]; try congruence.
                unfold exit_ok in Form. now rewrite Q,Return in Form. }
              destruct (wide_jump [] true true _ _ _ _ _ J Wide) as [(half & src & _ & _ & Sig & _)|[(v & z & k & h & Q & Ret & Sig & Nk & Nh & A & B0)|(front & half & src & z & _ & _ & Sig & _)]]; try congruence.
              2: { rewrite Return in Sig. destruct front; discriminate. }
              rewrite Return in Sig. injection Sig as <- <-.
              rewrite (numeric_code _ _ _ _ _ _ _ Nk Nh Q) in Here,Interior,Lines,Stay.
              rewrite Ret in Path,Skip,ReturnPath,Now,Kept |- *.
              pose proof Path as (t & init & first & Neg & Start & Reach).
              pose proof (BufferedLet.typed w md ge c _ how Program Facts (ex_intro _ t (ex_intro _ init (ex_intro _ first
                (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip))))))) as Reads.
              destruct (scalar_at md x (call_machine inner) st [] _ (b_label b) [] (JRets [v;z]) m fuel u false L v
                eq_refl X A (fun n off _ => Slot n L off) ltac:(intros nm ->; now left) State Reads) as [y Left].
              destruct (scalar_at md x (call_machine inner) st [] _ (b_label b) [] (JRets [v;z]) m fuel u false L z
                eq_refl X B0 (fun n off _ => Slot n L off) ltac:(intros nm ->; destruct v; cbn; auto) State Reads) as [y' Right].
              refine (BufferedBothExit.longs w md os a ge E0 route c root inner _ u resume (fn x) st (b_label b) v z xs lf cs m fuel caller d e
                (context x) ls K ro arrays y y' Test Now Stay ReturnPath ReturnedSpace PublicSaved
                Kept Waiting Origins SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow
                (body_frame _ _ _ _ _ Body0) Area Apart Return Left Right (proj2 Lines) Here Interior).
              - destruct (Saved m fuel) as (_ & _ & _ & _ & Point & _). exact (conj Normal (conj Names (conj Negative Point))).
              - exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))). }
         2: { destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try (destruct p; discriminate).
              change (fn_ret (fn x) = RClass (lane_class p)) in Return.
              specialize (Free ltac:(rewrite Return; destruct p; reflexivity)). subst locals.
              pose proof (Refund m eq_refl) as ReturnedSpace.
              destruct Form as [Form|Wide].
              { destruct (exit_jump _ _ _ _ _ J Form) as [[Q _]|[(src & _ & _ & Ty & _)|(half & src & _ & _ & Ty & _)]].
                - unfold exit_ok in Form. now rewrite Q,Return in Form.
                - rewrite Return in Ty. destruct p; discriminate.
                - rewrite Return in Ty. destruct p,half; discriminate. }
              destruct (wide_jump [] true true _ _ _ _ _ J Wide) as [(half & src & Q & Ret & Sig & Input)|[(v & z & k & h & _ & _ & Sig & _)|(front & half & src & z & _ & _ & Sig & _)]]; try congruence.
              rewrite Q in Here,Interior,Lines,Stay.
              assert (Half : half = SelectLanes.short p) by (destruct half,p; try reflexivity; rewrite Return in Sig; discriminate).
              subst half. rewrite Ret in Path,Skip,ReturnPath,Now,Kept |- *.
              pose proof Path as (t & init & first & Neg & Start & Reach).
              destruct (scalar_at md x (call_machine inner) st [] _ (b_label b) [] (JRet src) m fuel u (SelectLanes.short p)
                (if SelectLanes.short p then Single else Double) src ltac:(destruct p; reflexivity) X Input
                (fun n off _ => Slot n _ off) ltac:(intros nm ->; now left) State
                (BufferedLet.typed w md ge c _ how Program Facts (ex_intro _ t (ex_intro _ init (ex_intro _ first
                  (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [y Value].
              replace (if SelectLanes.short p then Single else Double) with (lane_class p) in Here,Interior,Lines,Stay by (destruct p; reflexivity).
              refine (BufferedBothExit.lane w md os a ge E0 route c root inner _ u resume (fn x) st (b_label b) src xs lf cs m fuel caller p d
                (context x) ls K ro arrays y Test Now Stay ReturnPath ReturnedSpace PublicSaved
                Kept Waiting Origins SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow
                (body_frame _ _ _ _ _ Body0) Area Apart Return Value (proj2 Lines) Here Interior).
              - destruct (Saved m fuel) as (_ & _ & _ & _ & Point & _). exact (conj Normal (conj Names (conj Negative Point))).
              - exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))). }
         cbn [type_of] in Return. destruct Form as [Form|Wide].
         2: { unfold wide_exit in Wide. destruct Return as [Return|[[Return _]|[Return _]]]; rewrite Return in Wide;
                destruct d as [[dest|]|]; cbn [SelectResult.result_type SelectCall.destination_type] in Wide;
                try destruct (temp_is_w _ _); destruct q; repeat match goal with
                | Wide : match ?t with _ => _ end = true |- _ => destruct t end; discriminate. }
         destruct d as [d|d].
         2: { destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try discriminate.
              change (fn_ret (fn x) = RClass Syntax.P) in Return.
              specialize (Free ltac:(now rewrite Return)). subst locals.
              pose proof (Refund m eq_refl) as ReturnedSpace.
              destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
              - unfold exit_ok in Form. now rewrite Return in Form.
              - rewrite Ret in Path,Skip,ReturnPath,Cells,Now,Kept |- *.
                destruct (BufferedEndLocals.follow _ _ _ _ _ _ K m ro u V Plain Keep Env Ready Path ReturnPath Cells)
                  as (_ & Live & Current).
                destruct (pair_at w md true true x (call_machine inner) st [] _ (b_label b) [] (JRet src) m fuel u src X Input State
                  (BufferedLet.typed w md ge c _ how Program Facts Live) ltac:(intros nm ->; now left)) as (addr & lw & cap & Pair & Value & _ & Root).
                refine (BufferedPairExit.pair w md os a ge E0 route c root inner _ u resume (fn x) st (b_label b) src xs lf cs m fuel caller d
                  (context x) ls K ro arrays addr lw cap Test Now Stay ReturnPath ReturnedSpace PublicSaved
                  Kept Waiting SavedMap Released (Saved m fuel) _ _ Links Limit Chain Borrow
                  (body_frame _ _ _ _ _ Body0) Area Apart Return Pair (Value ge) (Root K ro Current) (proj2 Lines) Here Interior).
                + destruct (direct_window _ _ _ _ _ _ _ _ _ _ _ _ (Saved m fuel)) as (_ & _ & Point & _).
                  exact (conj Normal (conj Names (conj Negative Point))).
                + exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old m fuel))))).
              - destruct half; congruence. }
         cbn [SelectResult.result_type] in Return.
         destruct (BufferedEndLocals.end_locals w md ge c (fn x) st locals _ (b_label b) xs (b_jump b) m fuel u _ _ K
           Program Ready Path P R Locals LiveState Out) as [[_ HiddenRows] Release].
         destruct (Release u (SelectRetained.history_at _ _ _ _ _ _ _ _ Kept)) as (after & Pop & History & Gone).
         destruct (SelectThunkFinish.pop_roots w md c _ _ m after fuel u K ro arrays ls Gone (HiddenRows after Pop) History Kept Waiting)
           as (Older & Held & Grow).
         refine (BufferedPlainExit.plain w md os a ge E0 route c root inner _ u resume (fn x) st locals (b_label b) (b_jump b) xs lf cs m after fuel caller d
           (context x) ls q K ro arrays Test Now Stay ReturnPath Pop Gone Grow (Refund after Pop) PublicSaved Held Older SavedMap Released
           (Saved after fuel) _ _ Links Limit Chain Borrow (body_frame _ _ _ _ _ Body0) Area Apart _ (proj2 Lines) Here Interior).
         - destruct (direct_window _ _ _ _ _ _ _ _ _ _ _ _ (Saved after fuel)) as (_ & _ & Point & _).
           exact (conj Normal (conj Names (conj Negative Point))).
         - exists parent,before,rest. exact (conj Suspended (conj Framed (conj NZ (conj Back (Old after fuel))))).
         - destruct (exit_jump _ _ _ _ _ J Form) as [[-> Void]|[(src & -> & Ret & RetType & Input)|(half & src & -> & Ret & RetType & Input)]].
           + unfold exit_ok in Form. destruct Return as [Return|[[Return _]|[Return _]]]; rewrite Return in Form; destruct d; discriminate || auto.
           + destruct Return as [Return|[[Return _]|[Return _]]]; rewrite Return in RetType; destruct d as [dest|]; cbn [SelectCall.destination_type] in RetType;
               try discriminate; destruct (temp_is_w caller dest); congruence.
           + destruct d as [dest|]; [|destruct Return as [Return|[[_ Bad]|[_ Bad]]]; try discriminate; rewrite Return in RetType; discriminate].
             rewrite Ret in Skip,Path. pose proof Path as (t & init & first & Neg & Start & Reach).
             destruct (integer_at md x (call_machine inner) st locals _ (b_label b) [] (JRet src) m fuel u _ src X Input Slot
               ltac:(intros v ->; now left) State (BufferedLet.typed w md ge c _ how Program Facts (ex_intro _ t (ex_intro _ init (ex_intro _ first
                 (conj Neg (conj Start (append_core _ _ _ _ _ Reach Skip)))))))) as [z Value].
             exists half,src,z. split; [exact Ret|]. split; [reflexivity|exact (conj RetType Value)]. }
  - destruct AtStart as (y & Y & Eq). rewrite Eq in Resume. now elim (fresh_cut md os Built y Y).
Qed.
End Dispatch.
