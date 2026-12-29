(** An indirect call enters the public label even if the compiler
    gave the body a private entry. The shim copies the first two
    stack words into registers before the body saves its arguments. *)

From Stdlib Require Import List String ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance Steps.
From Backend Require Import Asm Plan Layout Emit Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld Amd64AuditCompiler Amd64File
  Amd64StaticUsesLines Amd64LoopGuard Located LocatedAllocation Gimso SelectRep SelectStack SelectEntry SelectCall
  SelectReturn SelectMoves SelectDriver SelectInv SelectLocal SelectFragment SelectFile SelectDirect SelectLiveness
  SelectInvoke SelectPacket SelectFastStep SelectFastCall SelectInstall SelectHomes SelectReservation SelectWire
  SelectGenericStack SelectIndirectSetup SelectRelease SelectCallRoots.
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectResult SelectMixedWire SelectIndirectWords SelectTrace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Lemma preload_packet md g rc s u e R args xs zs t addr w :
  let entry := push_address (preload md g t) addr in
  packed rc s u e R args xs zs -> map fst (fn_params g) = map arg_class args ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  8 <= stack t -> SelectMixedWire.packet (Abi.fast_args args) zs (push_address t addr) (stack (push_address t addr)+8) ->
  initial w = entry -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g xs).
Proof.
  intros entry Given Params Unique Low Packet Init.
  set (pub := World (push_address t addr) (objects w) (read_only w) (authority w)).
  pose proof (SelectIndirectWords.packet_words pub _ _ _ _ _ _ _ _ Given Packet) as Read.
  assert (Layout : inputs g = SelectMixedWire.locations (Abi.fast_args args)).
  { unfold inputs,SelectMixedWire.locations,typed_locations. now rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  rewrite <- Layout in Read.
  assert (Transfer : forall loc, In loc (inputs g) ->
    incoming w (direct_location (direct_mode md g) loc) = incoming pub loc).
  { pose proof (SelectMixedWire.distinct_lanes (map word_class (Abi.fast_params (fn_params g))) bank 0 0
      (incl_refl _) ltac:(repeat constructor; cbn; intuition discriminate) ltac:(lia)) as L.
    change (map fst bank) with (form_short_regs Plan.Registers) in L.
    assert (Range : forall loc, In loc (inputs g) -> match loc with
      | LocReg r => In r (map fst bank) | LocXmm _ => True | LocStack i => 0 <= i < stack_words g end).
    { unfold inputs,stack_words,typed_locations. destruct (bank_locations _ _ _ _) as [[ls top] nx].
      intros loc Hit. pose proof (proj2 (proj2 (proj2 L)) loc Hit) as H. destruct loc; auto. }
    intros loc Hit. specialize (Range loc Hit). destruct (preload_fields md g t) as (Bytes & _ & Reg).
    assert (SP : stack (preload md g t) = stack t) by (apply Reg; discriminate).
    destruct loc as [r|r|i].
    - destruct Range as [<-|[<-|[<-|[<-|[]]]]]; unfold incoming,root_word; rewrite Init;
        unfold entry,preload; destruct (_ && _)%bool; try destruct (1 <? stack_words g); destruct (direct_mode md g); reflexivity.
    - now destruct (direct_mode md g).
    - assert (Copy : incoming w (LocStack i) = incoming pub (LocStack i)).
      { unfold incoming,Amd64AuditWorld.sp,pub. cbn [initial]. rewrite Init. fold (stack entry) (stack (push_address t addr)).
        unfold entry. rewrite !pushed_stack by lia. unfold push_address. cbn [bytes set_reg set_bytes].
        now rewrite Bytes,SP. }
      rewrite <- Copy. destruct (direct_mode md g) eqn:Mode; [|reflexivity].
      assert (Value : incoming w (LocStack i) = Some (read_at S64 (bytes t) (stack t + 8*i))).
      { rewrite Copy. change (Some (read_at S64 (bytes (push_address t addr)) (stack (push_address t addr)+8+8*i)) =
          Some (read_at S64 (bytes t) (stack t + 8*i))).
        rewrite pushed_stack by assumption. replace (stack t-8+8) with (stack t) by lia.
        unfold push_address. cbn [bytes set_reg set_bytes]. rewrite wrap_small by (pose proof (get_reg_range S64 RSP t); unfold stack in *; lia).
        rewrite read_write_at_apart; [reflexivity|change (Z.of_nat (size_bytes S64)) with 8; lia]. }
      cbn [direct_location]. destruct (i =? 0) eqn:Zero; [apply Z.eqb_eq in Zero; subst i|destruct (i =? 1) eqn:One; [apply Z.eqb_eq in One; subst i|reflexivity]].
      all: rewrite Value; unfold incoming,root_word; rewrite Init; unfold entry,preload; rewrite Mode,(proj2 (Z.ltb_lt 0 (stack_words g)) ltac:(lia)).
      + change (8*0) with 0. rewrite Z.add_0_r. destruct (1 <? stack_words g);
          change (Some (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t)))) = Some (read_at S64 (bytes t) (stack t)));
          now rewrite wrap_wrap,wrap_small by apply read_at_range.
      + rewrite (proj2 (Z.ltb_lt 1 (stack_words g)) ltac:(lia)).
        change (Some (wrap S64 (wrap S64 (read_at S64 (bytes t) (stack t+8)))) = Some (read_at S64 (bytes t) (stack t+8))).
        now rewrite wrap_wrap,wrap_small by apply read_at_range. }
  unfold direct_args,bindings. eapply packed_bind; [exact Given|exact Params|apply incl_refl|exact Unique| |now intros n].
  clear -Read Transfer. induction Read as [|x z ls more H Read IHRead]; [constructor|].
  constructor; [exact (eq_trans (Transfer x (or_introl eq_refl)) H)|].
  apply IHRead. intros loc Hit. apply Transfer. now right.
Qed.

(** The processor saves the address of the release instruction. The
    callee borrows the argument slots up to the caller's frame, and
    its return must release exactly those bytes. *)
Theorem invoke {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge
    {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    hs c s u pc f st b rest j cs m fuel pl rc d q n base off args xs zs g first bs init dst target
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let sy := Abi.module_symbols md in let lo := layout_of md in let outer := call_machine c in let pm := lo_place lo f in
  let res := SelectResult.result_binding rc d in let call := RawCall res (Tmp q) args in
  let l := mkLConfig (mkLFrame f st [] None (Exec b (call::rest) j)) cs m fuel in
  let lf := mkLFrame f st [] None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let ws := Abi.fast_args args in let pop := reservation ws in
  let lines := fast_send rc ws in let resume := (pc + List.length lines)%nat in
  validated md -> SelectRuntime.honest w rt -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> backed c u -> SelectRetained.resident w md c l u ->
  active_frame w md os a c s l u -> fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  local_objects f = [] -> call_home pm rc d -> packed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs -> 0 <= pop <= stack_slack - 16 ->
  lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) -> function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  (forall t, SelectRuntime.represents_memory w t m -> accessible S64 base t = true /\ line_at a (read_at S64 (bytes t) base) = Some dst) ->
  find_fn ge n = Some (Semantics.Defined g) ->
  (fn_ret g = SelectResult.result_type rc d \/ (fn_ret g = RClass L /\ SelectResult.result_type rc d = RClass W)) ->
  map fst (fn_params g) = map arg_class args -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> pop + 16 + depth r <= limit outer) ->
  (forall entry, packet_at g xs (direct_args md g) entry -> loaded (lo_place lo g) (bindings g xs) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> channel_window md os lf cs rc (SelectResult.result_slots d) pop resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cuts os md i = false) ->
  (forall t addr, let entry := push_address (preload md g t) addr in let next := entry_state g (init entry) first callers m fuel in
    lstep ge lo l next -> backed c entry -> SelectRetained.resident w md c next entry ->
    incoming_frame w md os a c (mkFunctionCall target g xs m entry) callers fuel -> packet_at g xs (direct_args md g) entry ->
    8 <= stack (preload md g t) -> limit outer - stack_slack <= stack entry -> stack entry + 8 + pop <= stack outer ->
    after c next dst (push_address t addr)) ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof.
  intros sy lo outer pm res call l lf callers ws pop lines resume Valid Honest Plain Reads Env Ready Path Back Roots State Neg
    Member Suffix Plan Ctx Framed Depth Objects Result Given Room Q Checked Aux Off Word Small Link Target Find Ret Params Blocks
    Fixed Reserve Load Label Cut Resume Window Site Here Inside Exit.
  refine (fast_segment LocalExit w md os a ge hs c s u l pc pl rc off base _ _ args xs zs after
    Ready Back Roots State Plan Ctx Framed Aux Off Word Given Room Here Inside _).
  intros k v t End Hist (_ & Map & BP & Reg) Top Bytes _ Wire At Open.
  change (S k = resume) in End. change (stack v + pop = stack u) in Top.
  destruct (Target _ Hist) as [Accessible Addr].
  pose proof State as [(p & r & P & R & Body) Area _ [ls [Chain Count]] _ Cont Align Limit _].
  change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
  specialize (Area _ _ Plan Ctx). pose proof (body_frame _ _ _ _ _ Body) as Frame.
  destruct (call_space _ _ _ _ _ _ _ _ Ready Back Chain Frame Area Framed Align Depth)
    as (Range & Floor & Aligned & _ & _ & NZ & Sep & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & SameLimit & SameThread). fold outer in High,SameLimit,SameThread.
  assert (Low : 0 <= limit outer - stack_slack /\ (tls outer + 24 <= limit outer - stack_slack \/ stack outer + 8 <= tls outer)).
  { destruct (SelectRuntime.ready_at _ _ _ Ready) as [[_ (spec & world & _ & _ & _ & Init & (_ & _ & _ & L & Away & _) & _)] _].
    unfold outer. rewrite Init. now split. }
  assert (Bound : (resume < List.length (output_lines os))%nat).
  { destruct Window as [AtResult _]. unfold release in AtResult. destruct (pop >? 0),d;
      specialize (AtResult 0%nat _ eq_refl); rewrite Nat.add_0_r in AtResult; apply nth_error_Some; congruence. }
  assert (Unique : forall x k, In (k,x) (fn_params g) -> In (P,x) (fn_params g) -> k = P).
  { pose proof (find_fn_in _ _ _ Find) as G. rewrite (proj1 Env) in G.
    intros x cl A B. apply (LocatedCuts.unique_class _ x cl P (valid_function_temps _ _ Valid G));
      unfold function_temps,Abi.body_params; rewrite Fixed; apply in_or_app; left; apply in_map_iff.
    - now exists (cl,x).
    - now exists (P,x). }
  set (pre := preload md g t). set (entry := push_address pre (address_of a resume)).
  set (next := entry_state g (init entry) first callers m fuel).
  assert (Pair : forall env, initial env = entry -> paired_at env
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    (fn_params g) [] (direct_args md g) (bindings g xs)).
  { intros env Init. exact (preload_packet md g _ _ _ _ _ _ _ _ t _ env Given Params Unique ltac:(change (8 <= stack v); lia) (Wire _) Init). }
  assert (Args : packet_at g xs (direct_args md g) entry) by (intros env Init; exact (packet_pair _ _ _ _ (Pair env Init))).
  assert (Size : List.length xs = List.length (fn_params g)).
  { apply (f_equal (@List.length class)) in Params. rewrite !length_map in Params.
    now rewrite (proj1 (packed_size _ _ _ _ _ _ _ _ Given)),Params. }
  assert (Step : lstep ge lo l next).
  { eapply raw_suspend with (g:=g) (xs:=xs)
      (fr:=Semantics.mkFrame g (bindings g xs) (map (fun xs => (fst xs,None)) (local_objects g)) None
        (Enter (b_label first) None)); [exact Q|exact Checked| |exact Find|exact (packet_conversion _ _ _ _ _ _ _ _ _ _ Given Params Ret)|
          exact (packet_frame_at _ _ _ _ Size Blocks Fixed)|exact (Load entry Args)].
    exact (packed_values _ _ _ _ _ _ _ _ ge Given). }
  destruct (current_call w md os a c s f cs Cont) as (parent & Eq & Borrow).
  set (post := fun dest l' t' => dest = Some (Named target) /\ l' = next /\ t' = push_address t (address_of a resume)).
  assert (Push : accessible S64 (stack t - 8) t = true).
  { change (accessible S64 (stack v - 8) v = true). unfold accessible. rewrite Map.
    apply (SelectTrace.stack_word _ _ _ _ _ Ready Back); fold outer; lia. }
  pose proof (indirect (result:=result) a parent ge lo post k target n base dst t l next) as Run.
  rewrite <- Eq in Run. assert (Stack : stack t = stack v) by reflexivity.
  specialize (Run Label Link ltac:(unfold t,prepare_fast; rewrite get_set_reg_same by easy; exact Small)
    Accessible Addr ltac:(lia) ltac:(lia) ltac:(lia) Push (rt_step _ _ _ _ Step) ltac:(unfold post; rewrite End; auto)).
  assert (Outer : fragment result a c ge lo post [indirect_line] k l t).
  { destruct Borrow as [->|[Borrow [at' Local]]]; [exact Run|]. rewrite Eq in Chain,Local.
    eapply (nested_fragment LocalExit); [exact Chain|exact Borrow|exact Local|exact Run]. }
  assert (Placed : placed_at (output_lines os) k [indirect_line]).
  { intros [|[|i]] line H; [|discriminate|discriminate].
    injection H as <-. now rewrite Nat.add_0_r. }
  refine (placed_segment FileCall.owned result a hs c ge lo (cuts os md) after post resume l _ [indirect_line] k l t
    (rt_refl _ _ _) Placed ltac:(cbn [List.length]; lia) ltac:(intros; lia) Outer).
  intros dest l' t' dst' _ (-> & -> & ->) To. change (label_pc (output_lines os) target = Some dst') in To.
  rewrite Label in To. injection To as <-. split; [exact Cut|].
  destruct (preload_fields md g t) as (B & M & G). fold pre in B,M,G.
  assert (SP : stack pre = stack v) by (rewrite <- Stack; apply G; discriminate).
  assert (Base : get_reg S64 RBP pre = get_reg S64 RBP u) by (rewrite G by discriminate; exact BP).
  assert (Mapped : mapped entry = mapped u) by (unfold entry,push_address; cbn [mapped set_reg set_bytes]; now rewrite M).
  pose proof (private_bounds md f pl rc s u Valid Member Plan Ctx Framed Area) as Bounds.
  destruct (push_packet_frame md outer cs s u ls lf (mkPending res None) pl rc pre (address_of a resume)
    Chain Plan Ctx Body (proj2 Range) ltac:(lia)
    ltac:(unfold tls; rewrite G by discriminate; change (get_reg S64 RDI (set_reg S64 RDI (tls s) v) = tls s);
      rewrite get_set_reg_same by easy; apply wrap_wrap)
    ltac:(intros p H _; rewrite B; apply Bytes; lia) Base
    ltac:(intros r _; rewrite G by (destruct r; discriminate); destruct r; apply Reg) ltac:(lia) Limit
    ltac:(rewrite (proj1 (proj2 Frame)); exact Bounds) ltac:(auto)) as [Saved Child].
  rewrite Framed in Child. fold entry in Child,Saved.
  assert (New : stack entry = stack u - pop - 8) by (unfold entry; rewrite pushed_stack; lia).
  assert (SameBytes : forall p, p < stack entry \/ stack u <= p -> bytes entry p = bytes u p).
  { intros p Away. unfold entry,push_address. cbn [bytes set_reg set_bytes]. unfold write_at. rewrite write_bytes_outside.
    - rewrite B. apply Bytes. lia.
    - change (Z.of_nat (size_bytes S64)) with 8. rewrite wrap_small; [lia|].
      pose proof (get_reg_range S64 RSP pre). fold (stack pre) in H. lia. }
  assert (Back' : backed c entry) by (intros p H; rewrite Mapped; now apply Back).
  assert (Change : private_change outer u entry).
  { intros p Away. split; [apply SameBytes; lia|now rewrite Mapped]. }
  assert (Same : forall p, stack s <= p -> bytes entry p = bytes u p) by (intros; apply SameBytes; lia).
  destruct (SelectMixedWire.wire_layout ws) as (_ & _ & Al & _ & Indices). fold pop in Al,Indices.
  assert (Align' : stack entry mod 16 = 8) by (rewrite New,Zminus_mod,(Zminus_mod (stack u) pop),Aligned,Al; reflexivity).
  assert (Incoming : forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.metadata_kept w u entry ->
    SelectRetained.incoming_roots w md K m ro entry (lc_frame next)).
  { intros K ro Active Meta. unfold SelectRetained.incoming_roots. cbn [next entry_state lc_frame lf_fn].
    rewrite (SelectRetained.fixed_body_params g Fixed), Fixed. intros name Param.
    assert (Temp : In (name,P) (pm_temps (lo_place lo g))).
    { unfold lo,layout_of. rewrite LocatedNeed.allocated_inventory. unfold function_temps,Abi.body_params. rewrite Fixed.
      apply in_or_app. left. apply in_map_iff. now exists (P,name). }
    pose proof (fun x => Load entry Args name P x Temp) as Loaded.
    pose proof (Pair (World entry m ro (fun _ => CNone)) eq_refl) as Paired.
    destruct (packet_root _ _ _ _ _ Paired Param) as (addr & low & p & lw & Src & Val & Word' & Root).
    exists addr,low,p,lw. split; [exact Src|]. split; [now apply Loaded|]. split; [exact Word'|].
    eapply SelectRetained.home_change with (K:=K) (m:=m) (ro:=ro); [exact (Root K ro Active)|reflexivity|auto|auto|exact Meta]. }
  pose proof (push_live w md ge c f st [] b [] rest j cs m fuel res None call g first bs (init entry)
    pl rc s u ls entry entry (Single.raw_call_defs _ _ _) Valid Plain Reads Env Ready Path Roots eq_refl Blocks Plan Ctx Body Chain (ex_intro _ rt Count)
    Saved eq_refl Child Mapped Change (fun p H _ => Same p H) (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  refine (Exit t _ Step Back' NextRoots _ Args ltac:(fold pre; lia) ltac:(fold pre entry; lia) ltac:(fold pre entry; lia)).
  destruct NextRoots as (K & ro & arrays & Heap & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Thread.
  assert (Packet : packet_bytes (mkFunctionCall target g xs m entry) = pop).
  { change (stack_bytes (stack_words g) = pop). unfold stack_words,typed_locations.
    now rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params). }
  assert (Slots : forall i, In (LocStack i) (inputs g) -> 0 <= i /\ 8*i + 8 <= pop).
  { unfold inputs,typed_locations. rewrite (packed_classes _ _ _ _ _ _ _ _ _ Given Params). exact Indices. }
  pose proof (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as EntryLimit. fold outer in EntryLimit.
  refine (push_snapshot w md os a Valid Honest c f st b rest j cs m fuel pl rc s u ls entry (SelectImportLane.General d) resume
    (Exec b (call::rest) j) target g xs Ready Back Neg State
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap) Change Same ltac:(fold outer; lia) ltac:(lia) Align' Ret Size _ _ _ Args
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Objects Result Resume _ Site (saved_address a pre resume Bound) _ _).
  - right. intros i Hit. specialize (Slots i Hit). cbn [call_machine]. fold outer. lia.
  - intros i Hit. exact (proj1 (Slots i Hit)).
  - intros p r Lower Alloc. specialize (Reserve _ _ Lower Alloc). lia.
  - now rewrite Packet.
  - now rewrite Packet.
  - rewrite Packet. change (stack entry + 8 + pop = get_reg S64 RBP pre - depth rc).
    destruct Frame as (Base' & Floor' & _). unfold at_slot in Floor'. lia.
Qed.
