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
From Backend Require SelectSuspended SelectRuntime SelectRetained SelectResult SelectMixedWire SelectIndirectWords SelectTrace SelectGenericWords SelectGenericRead SelectMixed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** A callback can reach any function in the file, including the caller
    itself. If the caller declares locals, the nested call rule therefore
    pays for all of them, even those it will declare after returning.
    The public call supplies the bindings and the running body supplies
    the credit, which can be smaller after an adapter has run. *)
Lemma save_dispatch w md c base s f st locals b cs m fuel v pl rc d q args rest :
  let call := RawCall d (Tmp q) args in
  let l := mkLConfig (mkLFrame f st locals None (Exec (b_label b) (call::rest) (b_jump b))) cs m fuel in
  let saved := mkLFrame f st locals None (Exec (b_label b) rest (b_jump b)) in
  In (IFunc f) md -> In b (fn_blocks f) -> In call (b_insts b) ->
  (local_objects f = [] -> locals = []) -> SelectLocalState.live w md c l v ->
  SelectLifetime.named f locals -> Forall (fun p => SelectLifetime.named (lf_fn (fst p)) (lf_locals (fst p))) cs ->
  SelectLocalState.body_credit w md base s f cs ->
  Abi.lower_function (Abi.module_symbols md) f = Some pl -> allocated_context (Abi.module_symbols md) f pl = Some rc ->
  saved_locals md base saved cs.
Proof.
  intros call l saved Member Block At Empty Live Named Older Paid Plan Ctx.
  assert (Nest : local_objects f <> [] -> SelectRuntime.nested md).
  { intro Has. exists f,b,f,d,args. repeat split; try assumption. right. right. now exists (Tmp q). }
  split.
  - split; [exact Empty|]. intros Has Pending.
    exact (proj2 (SelectRest.save_credit w md base s saved cs pl rc Empty (Nest Has) Named Older Paid Plan Ctx) Has Pending).
  - intro Has. exact (conj (or_intror (Nest Has)) (proj1 (Live Has))).
Qed.

Lemma preload_packet md g rc s u e R args xs ys zs t addr w :
  let entry := push_address (preload md g t) addr in
  SelectMixed.mixed rc s u e R args xs zs -> SelectGenericRead.adapted R (fn_params g) ys zs ->
  Semantics.same_words (map fst (fn_params g)) (map arg_class args) = true ->
  (forall n k, In (k,n) (fn_params g) -> In (P,n) (fn_params g) -> k = P) ->
  8 <= stack t -> SelectMixedWire.packet (Abi.fast_args args) zs (push_address t addr) (stack (push_address t addr)+8) ->
  initial w = entry -> paired_at w R (fn_params g) [] (direct_args md g) (bindings g ys).
Proof.
  intros entry Given Sent Match Unique Low Packet Init.
  set (pub := World (push_address t addr) (objects w) (read_only w) (authority w)).
  pose proof (SelectIndirectWords.packet_words pub _ _ _ _ _ _ _ _ g Given Match Packet) as Read.
  pose proof (preload_inputs md g t addr w Low Init) as Transfer.
  assert (X : xmm_bits (initial w) = xmm_bits (initial pub)).
  { rewrite Init. unfold entry,preload. destruct (_ && _)%bool; try destruct (1 <? stack_words g); reflexivity. }
  unfold direct_args,bindings. eapply bind_packet with (i:=0); [exact Sent|apply incl_refl|exact Unique| |now intros n].
  clear -Read Transfer X. fold pub in Transfer. revert Transfer zs Read.
  generalize (inputs g), (SelectGenericWords.params 0 (fn_params g)). intros ls ws. revert ls.
  induction ws as [|op ws IH]; intros [|loc ls] Transfer zs Read;
    inversion Read as [|? ? ? ? Word Rest]; subst; constructor.
  - specialize (Transfer loc (or_introl eq_refl)). cbn [fst snd] in Word |- *.
    unfold SelectMixed.arrived,incoming_float in Word |- *. destruct loc; destruct (direct_mode md g);
      cbn [direct_location] in Transfer |- *;
      repeat match goal with | |- context [if ?b then _ else _] => destruct b end;
      now rewrite ?Transfer,?X.
  - apply IH; [intros l Hit; apply Transfer; now right|exact Rest].
Qed.

(** The processor saves the address of the release instruction. The
    callee borrows the argument slots up to the caller's frame, and
    its return must release exactly those bytes. *)
Theorem invoke {OutsideStep : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge
    {result : FileCall.exit_contract} (LocalExit : SelectCall.local_exit result)
    hs c s u pc f st locals b rest j cs m fuel pl rc d q n base off args xs ys zs g first bs init dst target
    (after : function_call -> lconfig -> nat -> machine -> Prop) :
  let sy := Abi.module_symbols md in let lo := layout_of md in let outer := call_machine c in let pm := lo_place lo f in
  let res := SelectImportLane.binding_of rc d in let call := RawCall res (Tmp q) args in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (call::rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in let callers := (lf,mkPending res None)::cs in
  let ws := Abi.fast_args args in let pop := reservation ws in
  let lines := fast_send rc ws in let resume := (pc + List.length lines)%nat in
  validated md -> SelectRuntime.honest w rt -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> backed c u -> SelectRetained.resident w md c l u ->
  active_frame w md os a c s l u -> fuel < 0 -> In (IFunc f) md -> SelectSuspended.call_suffix lf ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> rc_framed rc = true -> depth rc mod 16 = 0 ->
  saved_locals md c lf cs ->
  SelectLocalState.live w md c l u -> SelectImportLane.dynamic_home pm rc d -> SelectMixed.mixed rc s u (view pm st)
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    args xs zs -> 0 <= pop <= stack_slack - 16 ->
  lookup q (view pm st) = Some (WPtr (mkPtr base (Fn n))) -> function_check_res ge (mkPtr base (Fn n)) = Some ok ->
  slot (rc_cx rc) KAux = Some off -> 8 <= off <= depth rc -> contents s u off = base -> wrap S64 base = base ->
  symbol_address rt (function_object_symbol (name_text n)) = Some (base-16) ->
  (forall t, SelectRuntime.represents_memory w t m -> accessible S64 base t = true /\ line_at a (read_at S64 (bytes t) base) = Some dst) ->
  find_fn ge n = Some (Semantics.Defined g) ->
  SelectResult.compatible_result (fn_ret g) (SelectImportLane.type_of rc d) ->
  indirect_call_conv g res args xs = Some (Converted ys None) ->
  Semantics.same_words (map fst (fn_params g)) (map arg_class args) = true ->
  SelectGenericRead.adapted
    (fun lw cap => forall K ro, SelectRetained.active_demands w md c l u K ro -> SelectRuntime.home_lower w K m ro u lw cap)
    (fn_params g) ys zs -> fn_blocks g = first::bs -> variadic_func g = false ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> SelectRuntime.local_target g r = true) ->
  (forall p r, Abi.lower_function sy g = Some p -> allocated_context sy g p = Some r -> pop + 16 + depth r <= limit outer) ->
  (forall entry, packet_at g ys (direct_args md g) entry -> loaded (lo_place lo g) (bindings g ys) (init entry)) ->
  label_pc (output_lines os) target = Some dst -> cuts os md dst = true ->
  resume_suffix md os resume -> channel_window md os lf cs rc (SelectImportLane.channels_of d) pop resume ->
  (forall m fuel, exists x, site os md x (mkLConfig lf cs m fuel) resume) -> placed_at (output_lines os) pc lines ->
  (forall i, (pc < i < resume)%nat -> cuts os md i = false) ->
  (forall t addr, let entry := push_address (preload md g t) addr in let next := entry_state g (init entry) first callers m fuel in
    lstep ge lo l next -> backed c entry -> SelectRetained.resident w md c next entry ->
    incoming_frame w md os a c (mkFunctionCall target g ys m entry) callers fuel -> packet_at g ys (direct_args md g) entry ->
    8 <= stack (preload md g t) -> limit outer - stack_slack <= stack entry -> stack entry + 8 + pop <= stack outer ->
    after c next dst (push_address t addr)) ->
  segment FileCall.owned result a hs ge lo (cuts os md) after c false l pc u.
Proof.
  intros sy lo outer pm res call l lf callers ws pop lines resume Valid Honest Plain Reads Env Ready Path Back Roots State Neg
    Member Suffix Plan Ctx Framed Depth Objects Cells Result Given Room Q Checked Aux Off Word Small Link Target Find Ret Conv Match Sent Blocks
    Fixed PaidTarget Reserve Load Label Cut Resume Window Site Here Inside Exit.
  refine (fast_segment LocalExit w md os a ge hs c s u l pc pl rc off base _ _ args xs zs after
    Ready Back Roots State Plan Ctx Framed Aux Off Word Given Room Here Inside _).
  intros k v t End Hist (_ & Map & BP & Reg) Top Bytes _ Wire At Open.
  change (S k = resume) in End. change (stack v + pop = stack u) in Top.
  destruct (Target _ Hist) as [Accessible Addr].
  pose proof State as [(p & r & P & R & Body) _ Area _ [ls [Chain Count]] _ Cont Align Limit _].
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
  { destruct Window as [AtResult _]. unfold release in AtResult. destruct (pop >? 0),d as [[]|p n'|x y];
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
    (fn_params g) [] (direct_args md g) (bindings g ys)).
  { intros env Init. exact (preload_packet md g _ _ _ _ _ _ _ _ _ t _ env Given Sent Match Unique ltac:(change (8 <= stack v); lia) (Wire _) Init). }
  assert (Args : packet_at g ys (direct_args md g) entry) by (intros env Init; exact (packet_pair _ _ _ _ (Pair env Init))).
  assert (Size : List.length ys = List.length (fn_params g)).
  { clear -Sent. induction Sent; cbn; congruence. }
  assert (Step : lstep ge lo l next).
  { eapply raw_suspend with (g:=g) (xs:=xs)
      (fr:=Semantics.mkFrame g (bindings g ys) (map (fun xs => (fst xs,None)) (local_objects g)) None
        (Enter (b_label first) None)); [exact Q|exact Checked| |exact Find|exact Conv|
          |exact (Load entry Args)].
    - exact (SelectMixed.mixed_values _ _ _ _ _ _ _ _ ge Given).
    - unfold packet_frame. now rewrite Blocks,Fixed,<- Size,Nat.ltb_irrefl,firstn_all. }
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
    eapply SelectRetained.home_change with (K:=K) (m:=m) (ro:=ro); [exact (Root K ro Active)|reflexivity|auto|auto|auto|exact Meta]. }
  pose proof (push_live w md ge c f st locals b [] rest j cs m fuel res None call g first bs (init entry)
    pl rc s u ls entry entry (proj1 (proj1 Objects)) Framed Cells eq_refl (Single.raw_call_defs _ _ _) Valid Plain Reads Env Ready Path Roots eq_refl Blocks Plan Ctx Body Chain (ex_intro _ rt Count)
    Saved eq_refl Child Mapped Change (fun p H _ => Same p H) (ex_intro _ os (ex_intro _ rt (ex_intro _ a
      (conj (SelectRuntime.linked_origins _ _ Honest) (conj Back (conj Member State)))))) Incoming) as NextRoots.
  refine (Exit t _ Step Back' NextRoots _ Args ltac:(fold pre; lia) ltac:(fold pre entry; lia) ltac:(fold pre entry; lia)).
  destruct NextRoots as (K & ro & arrays & Heap & _).
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 Saved)))))) as Thread.
  destruct (SelectIndirectWords.matching_layout _ _ Match) as [Packet Layout].
  change (packet_bytes (mkFunctionCall target g ys m entry) = pop) in Packet.
  assert (Slots : forall i, In (LocStack i) (inputs g) -> 0 <= i /\ 8*i + 8 <= pop).
  { change (inputs g = SelectMixedWire.locations ws) in Layout. rewrite Layout. exact Indices. }
  pose proof (proj1 (proj2 (chain_bounds _ _ _ _ _ _ Child))) as EntryLimit. fold outer in EntryLimit.
  assert (Home : local_home pm rc d) by (destruct d as [|[|] dst'|]; contradiction || exact Result).
  refine (push_snapshot w md os a Valid Honest c f st locals b rest j cs m fuel pl rc s u ls entry d resume
    (Exec b (call::rest) j) target g ys Ready Back Neg State
    (SelectRetained.metadata_at _ _ _ _ _ _ _ _ Heap) Change Same ltac:(fold outer; lia) ltac:(lia) Align' Ret Size _ _ _ Args
    Chain Count Saved Child Framed NZ Member Suffix Plan Ctx Objects Home Resume _ Site
    ltac:(unfold entry; rewrite (saved_address a pre resume Bound), <- End; apply (Amd64File.returns_to _ _ a _ _ _ At); now rewrite End) _ _ Fixed PaidTarget).
  - right. intros i Hit. specialize (Slots i Hit). cbn [call_machine]. fold outer. lia.
  - intros i Hit. exact (proj1 (Slots i Hit)).
  - intros p r Lower Alloc. specialize (Reserve _ _ Lower Alloc). lia.
  - rewrite Packet. now left.
  - now rewrite Packet.
  - rewrite Packet. change (stack entry + 8 + pop = get_reg S64 RBP pre - depth rc).
    destruct Frame as (Base' & Floor' & _). unfold at_slot in Floor'. lia.
Qed.
