(** A fence, a constant pointer offset and an integer copy can all
    advance the public execution without changing the heap. The private
    [[frame]] supplies the slots for spills and pointer bounds. *)
From Backend Require BufferedFrame BufferedCut BufferedAdvance FixedPublic FixedSender.
From Backend Require BufferedOrigin.
From Backend Require BufferedLet.
From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64Survives Located LocatedAllocation LocatedTyped LocatedNeed
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectRouting SelectLetRoute SelectInv SelectLet SelectCompare
  SelectALU SelectSpill SelectLayout SelectWindows SelectTerms.
From Backend Require RootCut RootAdvance RootReturn AdapterCases OpenLocated Ledger PacketTransfer.
From Backend Require Import SelectFence SelectJump SelectCopy SelectIdentity SelectFamilies RootPositionRows Amd64FlightAdd.
From Backend Require SelectFlight BufferEntry ProviderDelivery.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Positions.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (out : FileCall.exit_contract).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Let lo := layout_of md.
Local Open Scope nat_scope.

(** The processor executes one fence. The IR also skips the source
    locations that the compiler discarded on either side. *)
Theorem fence_row : BufferedLet.handles (OutsideStep:=effect) w md os a ge out route fam_fence.
Proof.
  intros Origins saved how x c root sites l pc u rep Test Ok Site Cut Inv Public Account Leaf. unfold fam_fence in Ok.
  destruct (action x) as [| |ord eb off e| |] eqn:Act; try discriminate.
  destruct e as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate.
  assert (Line : exists op, emitted x = [ins0 op []] /\ op <> "call"%string /\
    uninterrupted (outside_code (output_lines os)) (ins0 op []) = true /\
    file_decode (output_lines os) (ins0 op []) = Some (Extra Mfence)).
  { unfold emitted. rewrite Act. unfold fence in Ok.
    repeat match type of Ok with (match ?v with _ => _ end) = _ => destruct v end; try discriminate.
    all: eexists; split; [reflexivity|split; [discriminate|split; reflexivity]]. }
  destruct Line as (op & Lines & NotCall & Straight & Decode).
  assert (Empty : resumes os md x = []) by (apply no_resumes; rewrite Lines; now constructor).
  pose proof Site as (X & Fn & Listing & Match). pose proof Inv as [_ _ _ _ _ _ _ _ _ Phase _ _ _].
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off (EPlain idx (PInst (FPlain i))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|]. now rewrite Empty in R. }
  clear Match. destruct Here as [Start At].
  destruct Phase as [[_ Phase]|[Suffix _]]; [|subst pc; now elim (fresh_cut _ _ Built _ X)].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry State]|l pc u r z Resume _ _|].
  4: { destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,At. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    pose proof Aligned as (Name & _ & _ & _ & _ & _ & All). apply Forall_app in All as [_ All].
    destruct (fence_source _ _ _ Ok (Forall_inv All) Pick) as (lead & trail & Shape & Head & Last).
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as (Cut' & locs & rest & Tail & Skip & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Shape,Tail,Name,<- app_assoc in Point.
    cbn [app] in Point. rewrite app_assoc in Point. subst pt.
    assert (End : start os x + List.length (emitted x) =
      S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g])))).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    refine (BufferedAdvance.lift_position effect w md os a ge route saved how c root Test sites out rep Leaf x entry _ _ u (emitted x)
      (after_let (fn x) locals cs (eb_label eb) rest (b_jump b) m fuel) _ Origins Site Inv Public Account Pos _ State ltac:(discriminate) _ _ _).
    + rewrite Lines. intros line [<-|[]] v. now apply ordinary_here.
    + rewrite Lines. discriminate.
    + rewrite Lines. intros _ Active postcondition j Placed. cbn [fragment_with].
      split; [eexists; split; [exact Decode|intros; discriminate]|]. intro h.
      rewrite (extra_decoded a h j _ _ u Decode). cbn [extra_step].
      assert (EmptyTail : prepared_insts (trail ++ locs) = []) by
        (unfold prepared_insts in *; now rewrite flat_map_app,Last,Skip).
      pose proof (fence_reach ge (layout_of md) (fn x) st locals cs (eb_label eb) lead (trail ++ locs)
        rest (b_jump b) m fuel i Ok Head EmptyTail) as Path'.
      exists (cursor (fn x) st locals cs (eb_label eb) rest (b_jump b) m fuel). split.
      * exact (local_run _ _ _ _ _ Path').
      * left. split; [reflexivity|]. split.
        -- split; [split; [reflexivity|now exists st]|exact Active].
        -- split; [|exists []; split; [exact Path'|split; [|now apply fixed_slots]]].
           2: { split; [reflexivity|]. split; [|now apply unchanged_words].
                symmetry. unfold pending_locals. cbn [cursor lc_frame lf_at].
                rewrite (skip_declarations _ _ Head). destruct i; try discriminate;
                  exact (skip_declarations _ rest EmptyTail). }
           unfold private_effect. repeat split; try reflexivity. intros home cap Cell _. now exists home.
    + rewrite Lines. cbn [List.length]. intros; lia.
    + intros dst next j _ [-> [st' ->]] Dest. cbn [destination] in Dest. subst j. rewrite End.
      split; [exact Cut'|]. split; [apply Site'; [reflexivity|now rewrite Name]|].
      split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x other Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.
Local Open Scope Z_scope.

(** A copy or offset can end before a string of source locations.
    We follow those silent IR steps to the next machine cut. *)
Lemma fallthrough saved how c sites (rep : function_call -> lconfig -> nat -> machine -> Prop) x root l pc u n eb k op i : SelectRuntime.origin_links w rt -> BufferedOrigin.buffered c = true ->
  (forall next j v, (exists y, site os md y next j) -> BufferedCut.current w md os a ge saved how true sites [] c root next j v -> OpenLocated.open_reached effect md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) -> action x = Instruction n eb k op -> plain_lines x = true ->
  (forall xs, source_shape op xs -> xs = [i]) ->
  site os md x l pc -> BufferedCut.current w md os a ge saved how true sites [] c root l pc u ->
  OpenLocated.open_reached effect md ge c l -> Ledger.account w (call_memory c) (lc_mem l) ->
  (forall s0 st locals cs b rest j m fuel, let curr := at_inst (fn x) st locals cs b (i::rest) j m fuel in
    active_frame w md os a root s0 curr u -> active md s0 curr u -> located_operands lo curr ->
    private_impl (fun _ => out c) md (BufferedOrigin.lender c) s0 a ge lo (reinst_lines (context x) b op) curr u
      (fun dst next => dst = None /\ exists last, next = at_inst (fn x) last locals cs b rest j m fuel)) ->
  run_by route (OutsideStep:=effect) BufferEntry.owned (out) ge lo (cuts os md) rep c false l pc u.
Proof.
  intros Origins Test Leaf Act Plain Shape Site Inv Public Account Local. pose proof Site as (X & Fn & List & Match).
  destruct (plain_facts md os a x Plain) as (Nonempty & No & Stay).
  unfold matches in Match. rewrite Act in Match. pose proof Inv as [Ready _ _ Program Path _ _ _ _ Phase _ _ _].
  destruct Phase as [[_ Phase]|[Suffix _]].
  2: { destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
       destruct Match as [[-> _]|[Bad _]]; [now elim (fresh_cut _ _ Built _ X)|rewrite No in Bad; contradiction]. }
  destruct Phase as [inner fr st cs fuel pc u Fr _ _ _ _|l pc u Control [s0 CurrentFrame] _|l pc u r d Resume _ _|].
  4: { contradiction. }
  - unfold call_frame in Fr. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Fr as <-. cbn [lc_frame placed lf_at fr_at] in Match. now destruct (variadic_func _).
  - destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & Locals & NegFuel & _).
    cbn [lc_frame lc_callers lf_doomed lf_locals lf_fn lf_at] in Fn,Match,Doom,Locals.
    subst f doom. destruct pt as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> At]|[Bad _]]; [|rewrite No in Bad; contradiction].
    pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
    pose proof At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Form).
    pose proof (Shape _ Form) as Src. rewrite Src in Point. injection Point as -> -> ->.
    assert (Al : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (rewrite <- app_assoc; exact Aligned).
    destruct (suffix_site os md x X List n b eb (pre ++ [g]) post B E Al) as (Cut & locs & rest & Parts & Empty & Next).
    rewrite <- app_assoc in Parts. cbn [app] in Parts. rewrite Parts in *.
    rewrite flat_map_app,Prefix in Cut,Next. cbn [flat_map] in Cut,Next. rewrite Pick,!app_nil_r,flat_map_app,length_app,Nat.add_assoc in Cut,Next.
    cbn [flat_map] in Cut,Next. rewrite app_nil_r in Cut,Next.
    set (here := at_inst (fn x) st locals cs (b_label b) (i :: locs ++ rest) (b_jump b) m fuel).
    set (successor := fun (dst : option target) last => dst = None /\ exists s,
      last = at_inst (fn x) s locals cs (b_label b) rest (b_jump b) m fuel).
    assert (Code : emitted x = reinst_lines (context x) (b_label b) op) by (unfold emitted; now rewrite Act,(proj1 Aligned)).
    refine (BufferedAdvance.lift_position effect w md os a ge route saved how c root Test sites out rep Leaf x s0 here _ u (emitted x)
      successor (Stay route) Origins Site Inv Public Account Pos Nonempty CurrentFrame ltac:(discriminate) _
      (straight md os Built _ _ X eq_refl No) _).
    + intros Bound Active end_at.
      pose proof (Local s0 st locals cs (b_label b) (locs ++ rest) (b_jump b) m fuel CurrentFrame Active
        (BufferedLet.typed _ _ _ _ _ _ Program Ready Path) Bound Active) as Impl.
      rewrite <- Code in Impl. unfold plain_lines in Plain.
      destruct (emitted x) as [|line tail]; [contradiction|]. intros j Placed.
      eapply settle; [exact Plain|discriminate| |exact (Impl j Placed)].
      intros dst last v _ [[[-> [s ->]] Rep] Effect]. exists (at_inst (fn x) s locals cs (b_label b) rest (b_jump b) m fuel).
      split; [now apply skip_locations|]. split; [split; [split; [reflexivity|now exists s]|exact Rep]|].
      destruct Effect as [Same (ds & Steps & (Names & Later & Words) & Flow)]. split; [exact Same|].
      exists ds. split; [eapply rt_trans; [exact Steps|now apply local_locations]|].
      split; [|exact Flow]. split; [exact Names|]. split; [|exact Words].
      etransitivity; [|exact Later]. symmetry. exact (skip_declarations _ rest Empty).
    + intros dst last j Reach [-> [s ->]] Dst. unfold destination in Dst. subst j.
      unfold start,emitted. rewrite Act. split; [exact Cut|]. split; [now apply Next|].
      split; [reflexivity|]. split; [exact Locals|]. split; [exact NegFuel|intros; discriminate].
  - destruct (lf_at (lc_frame l)) as [|name [pred|]|]; try contradiction.
    destruct Match as [[-> _]|[Bad _]]; [now elim (fresh_cut _ _ Built _ X)|rewrite No in Bad; contradiction].
Qed.

(** Adding an immediate changes the pointer address. The destination
    receives the same [[lower]] even when it uses another slot. *)
Theorem flight : BufferedLet.handles (OutsideStep:=effect) w md os a ge out route fam_flight.
Proof.
  intros Origins saved how x c root sites l pc u rep Test Ok Site Cut Inv Public Account Leaf. pose proof (proj1 Site) as X.
  pose proof Inv as [_ _ _ [Valid _] _ _ _ _ _ _ _ _ _].
  destruct (flight_spec x Ok) as (n & eb & k & idx & p & d & delta & Act & Check).
  unfold flight_ok in Check. destruct (integer_immediate _ _) as [iv|] eqn:Imm; [|discriminate].
  rewrite !andb_true_iff,negb_true_iff in Check.
  destruct Check as [[[[[[NZ Input] Dest] Write] From] To] Plain].
  refine (fallthrough saved how c sites rep x root l pc u _ _ _ _ (flight_add p d delta) Origins Test Leaf Act Plain (fun _ H => H) Site Inv Public Account _).
  intros s0 st locals cs b rest j m fuel curr CurrentFrame State Reads.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  unfold register_input in Input. destruct (pm_home _ _) as [src| |] eqn:Home; try discriminate.
  destruct (temp_at md Valid _ _ _ X Input) as [PI PK]. destruct (temp_at md Valid _ _ _ X Dest) as [DI DK].
  destruct (dest_reg md true false x d s0 u Write) as (dst & Dst & Out).
  destruct (lower_at _ _ From) as (from & SlotP & LowP). destruct (lower_at _ _ To) as (dest & SlotD & LowD).
  specialize (Reads p P (or_introl eq_refl)). cbn [curr at_inst lc_frame lf_fn lf_store] in Reads. rewrite Pm in Reads.
  destruct (Reads PI) as (v & _ & Read & _).
  assert (Ptr : exists addr cap, v = WPtr (mkPtr addr cap)).
  { unfold read_temp in Read. destruct (st (pm_home _ _)) as [[addr| |]| |]; try discriminate.
    destruct (st (pm_lower _ _)) as [| |cap]; try discriminate. injection Read as <-. now exists addr,cap. }
  destruct Ptr as (addr & cap & ->).
  refine (SelectFlight.immediate_flight md (BufferedOrigin.lender c) s0 a ge (lowered x) (context x) idx (fn x) st locals cs b rest j m fuel
    p d delta iv src dst from dest addr cap u Plan Ctx _ _ _ _ (reg_at _ _ _ Home) _ Dst _ SlotP _ SlotD _ _ _ Imm NZ).
  all: unfold lo,layout_of in Pm; try rewrite Pm; try assumption.
  intros _. split.
  - exact (free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl PI (or_intror (conj eq_refl (eq_sym LowP)))).
  - exact (free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl DI (or_intror (conj eq_refl (eq_sym LowD)))).
Qed.

(** A register copy can disappear when both operands have the same
    home. The nonempty instruction check excludes that case here. *)
Theorem copy : BufferedLet.handles (OutsideStep:=effect) w md os a ge out route fam_copy.
Proof.
  intros Origins saved how x c root sites l pc u rep Test Ok Site Cut Inv Public Account Leaf. pose proof (proj1 Site) as X.
  pose proof Inv as [_ _ _ [Valid _] _ _ _ _ _ _ _ _ _].
  destruct (copy_spec x Ok) as (n & eb & k & idx & d & half & src & Act & Check).
  unfold copy_ok in Check. rewrite !andb_true_iff in Check. destruct Check as [[[Dest Write] Input] Plain].
  refine (fallthrough saved how c sites rep x root l pc u _ _ _ _ (Let d (if half then W else L) Copy [src]) Origins Test Leaf Act Plain _ Site Inv Public Account _).
  { destruct half; auto. }
  intros s0 st locals cs b rest j m fuel curr CurrentFrame State Reads.
  destruct (item_facts _ _ X) as (_ & _ & Plan & Ctx & _).
  assert (Pm : lo_place lo (fn x) = placement_of x).
  { change (function_placement (Abi.module_symbols md) (fn x) = placement_of x). unfold function_placement. now rewrite Plan,Ctx. }
  destruct (temp_at md Valid _ _ _ X Dest) as [DI DK].
  destruct (integer_at md x s0 st locals cs b (Let d (if half then W else L) Copy [src] :: rest) j m fuel u half src X Input
    (fun t k off InT Home => free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl InT (or_introl (eq_sym Home)))
    ltac:(intros v ->; now left) State Reads) as [z Value].
  assert (Out : output_home (placement_of x) (context x) s0 u d).
  { apply orb_true_iff in Write as [Reg|Slot].
    - now destruct (dest_reg md true false x d s0 u Reg) as (? & _ & Out).
    - unfold spilled in Slot. destruct (pm_home _ _) as [|off|] eqn:Home; try discriminate.
      destruct (spill_at _ _ _ Home) as [No Place]. unfold output_home. rewrite No. exists off.
      split; [exact Place|]. split; [exact Home|]. exact (free_slot w md os a _ _ _ _ _ _ _ _ X CurrentFrame eq_refl DI (or_introl (eq_sym Home))). }
  rewrite <- Pm in DI,DK,Out.
  pose proof (memory_copy (result:=fun _ => out c) md (BufferedOrigin.lender c) s0 a ge _ _ idx _ st locals cs b rest j m fuel d half src u z Plan Ctx DI DK Value Out) as Move.
  destruct src as [t| |]; [|apply Move; discriminate|contradiction].
  destruct (nm_find d (rc_reg (context x))) as [r|] eqn:Dst; [|apply Move; congruence].
  destruct (nm_find t (rc_reg (context x))) as [s|] eqn:Src; [|apply Move; congruence].
  unfold output_home in Out. rewrite Dst in Out. destruct Out as [Home Saved].
  unfold input_word in Value. rewrite Src in Value. destruct Value as [Lookup ->].
  refine (register_copy md (BufferedOrigin.lender c) s0 a ge _ _ idx _ st locals cs b rest j m fuel d half t u s r Plan Ctx Src Dst _ DI DK Home Saved (Lookup ge)).
  destruct (String.eqb (hreg64 s) (hreg64 r) && (negb half || temp_is_w (context x) t)) eqn:Erased; [|reflexivity].
  unfold plain_lines,emitted in Plain. rewrite Act in Plain.
  destruct half; unfold reinst_lines,rpinst_lines,rlet_lines in Plain; rewrite Dst in Plain;
    unfold rint_op_into,rload_into in Plain; rewrite Src in Plain; cbn [class_half] in Plain; rewrite Erased in Plain; discriminate.
Qed.
End Positions.
