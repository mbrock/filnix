(** Pointer arithmetic changes the address while preserving the pointer's
    [[lower]]. Conversion to an integer copies only the address. Both
    instructions read the private frame and leave the public heap alone. *)
From Stdlib Require Import List String Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitInst Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AllocatedHome Amd64StaticUsesLines
  Amd64File Amd64Compiled Amd64AuditCompiler Amd64Survives Located LocatedAllocation LocatedTyped LocatedNeed
  Gimso SelectRep SelectFile SelectFragment SelectMoves SelectDriver SelectRouting SelectLetRoute SelectInv SelectLet SelectCompare
  SelectALU SelectSpill SelectOffset SelectCarry SelectLoadForm SelectLoad SelectFlightInputs SelectNoLower SelectLayout SelectWindows.
From Backend Require Amd64EmitFusion LocatedCuts SelectFused SelectAccessSetup.
From Backend Require Import SelectAdjust SelectAddress SelectTerms.
From Backend Require RootCut RootAdvance RootLet RootReturn AdapterCases OpenLocated Ledger PacketTransfer RootPaths.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Section Positions.
Context (effect : OpenIR.effect) (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (route : routing a) (c : function_call).
Hypothesis Built : force_pieces (module_code_allocated md) = Some os.
Hypothesis Origins : SelectRuntime.origin_links w rt.
Hypothesis Test : PacketRoot.adapter c = true.
Let sites := RootKind.support w md os a route.
Let rep := AdapterCases.either effect w md os a ge route c.

(** Neither instruction leaves a pending return move. *)
Lemma leaf root next j v : (exists y, site os md y next j) ->
  RootCut.current w md os a ge true sites [] c root next j v ->
  OpenLocated.open_reached effect md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v.
Proof. intros At After Reach Bank. split; [reflexivity|]. split; [exact At|]. left. now exists root. Qed.

(** The flight can share a slot with its input even when its result
    needs a new register. *)
Theorem adjustment_row : AdapterCases.handles effect w md os a ge route c [] (fun x _ => fam_adjust x = true).
Proof.
  intros item l pc u root Site Cut Machine Ok Inv Open Account.
  destruct (adjustment _ Ok) as (ord & eb & off & idx & d & t & x & y & n & Act & Check & Lines & Unary).
  assert (Empty : resumes os md item = []).
  { apply SelectFused.no_returns. unfold active_lines in Lines. destruct (emitted item); [discriminate|exact Lines]. }
  assert (NE : emitted item <> []) by (unfold active_lines in Lines; destruct (emitted item); discriminate).
  pose proof Site as (X & Fn & List & Match). pose proof Inv as [Ready _ _ Program Path _ _ _ _ Phase _ _ _].
  pose proof (ImageOrigin.initial _ _ _ Ready) as G. unfold ImageOrigin.source in G. rewrite Test in G.
  pose proof (proj1 Program) as V.
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os item /\ instruction_at item ord eb off (EPlain idx (PInst (FPlain (adjust d t x y n)))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|]. now rewrite Empty in R. }
  clear Match. destruct Here as [Start At].
  destruct Phase as [[_ Phase]|[Suffix _]]; [|subst pc; now elim (SelectFamilies.fresh_cut _ _ Built _ X)].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry State] _|l pc u r z Resume _ _|].
  4: { destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct At as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel]. destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,At. subst f doom.
    pose proof (instruction_position os _ _ _ _ _ _ Act At) as Pos.
    destruct At as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Shape).
    change (source g = [adjust d t x y n]) in Shape. pose proof Aligned as (Name & _ & Body & Ops & _).
    destruct (item_facts _ _ X) as (Member & _ & Plan & Ctx & _). apply nth_error_In in Member.
    assert (Next : aligned (lowered item) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md item X List ord b eb (pre ++ [g]) post B E Next)
      as (Cut' & locs & rest & Tail & Skip & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Shape,Tail,Name in Point. cbn [app] in Point. subst pt.
    assert (End : (start os item + List.length (emitted item))%nat =
      (S (List.length (before_block os (index item) (fn item) (lowered item) (context item) ord)) +
       List.length (flat_map (reinst_lines (context item) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    refine (RootAdvance.position_run effect w md os a ge route c root Test sites _ rep (leaf root) item entry _ _ u (emitted item)
      (after_let (fn item) locals cs (eb_label eb) rest (b_jump b) m fuel) _ Origins Site Inv Open Account Pos NE State ltac:(discriminate) _ _ _).
    + unfold emitted. rewrite Act. cbn [reinst_lines rpinst_lines adjust].
      unfold rflight_lines. cbn zeta. destruct (nm_find d _), (shared_lower _ _ _), t, n;
        cbn [adjust_op adjust_args rflight_addr_into];
        repeat first [apply append_stays | apply add_stays | apply sub_stays | apply into_stays
          | apply slot_stays | apply SelectAccessSetup.lower_stays
          | apply ins_stays; [discriminate|] | solve [intros line []]].
    + unfold emitted in NE |- *. rewrite Act in NE |- *.
      refine (adjust_impl md a ge item (PacketTransfer.physical c) entry st locals cs (eb_label eb) locs rest (b_jump b) m fuel d t x y n u
        Plan Ctx Skip _ Check Unary NE _ (RootReturn.typed _ _ _ _ _ Program G Path)).
      * intros k K. unfold layout_of in K. rewrite allocated_inventory in K.
        apply (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V Member) K).
        apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|].
        apply in_or_app. right. apply in_flat_map. exists (adjust d t x y n). split; [|now left].
        rewrite Body,flat_map_app. apply in_or_app. left. apply in_or_app. right. cbn [flat_map]. rewrite Shape. now left.
      * intros name k slot T H. cbn [layout_of allocated_layout lo_place] in T,H. unfold function_placement in T,H.
        rewrite Plan,Ctx in T,H. exact (slots _ _ _ _ _ _ _ _ State _ _ name k slot Plan Ctx T H).
    + intros j Range. apply (window_interior os md item (start os item) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range.
    + intros dst next j _ [-> [st' ->]] Dest. cbn [destination] in Dest. subst j. rewrite End.
      split; [exact Cut'|]. split; [apply Site'; [reflexivity|now rewrite Name]|].
      split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (other & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md item other Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

(** When the address lives on the stack, the public path identifies
    the value and the physical loan permits the load. *)
Theorem address_row : AdapterCases.handles effect w md os a ge route c [] (fun x _ => fam_address x = true).
Proof.
  intros x l pc u root Site Cut Machine Ok Inv Open Account.
  pose proof Inv as [Ready _ _ Program Path _ _ Anchor _ Phase _ _ _].
  pose proof (ImageOrigin.initial _ _ _ Ready) as G. unfold ImageOrigin.source in G. rewrite Test in G.
  pose proof Program as (V & Plain & Keep & _).
  assert (Sites : RootLet.let_sites_by w md os a ge route address_ok (fun _ _ _ _ _ => False)).
  { clear -V Plain Keep Built. apply (RootLet.home_sites_by _ _ _ _ _ route _ _ V Plain Keep Built).
    intros x ord eb off idx d k o args Act Ok.
    destruct (address_shape _ _ _ _ _ Ok) as (arg & -> & -> & -> & _).
    split; [left; now right|]. split; [contradiction|]. apply no_resumes. unfold emitted.
    rewrite Act,address_code,Forall_app. split.
    - unfold address_lines,rload_into,load_const_reg,with_slot. destruct arg; repeat match goal with
      | |- context [if ?b then _ else _] => destruct b
      | |- context [match nm_find ?n ?m with _ => _ end] => destruct (nm_find n m)
      | |- context [match slot ?cx ?key with _ => _ end] => destruct (slot cx key)
      end; repeat constructor.
    - unfold write_back,slot_store,with_slot. destruct (nm_find d _); [|destruct (slot _ _)]; repeat constructor. }
  unfold fam_address,let_family in Ok. apply andb_true_iff in Ok as [Ok Src].
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  destruct (address_shape _ _ _ _ _ Ok) as (arg & -> & -> & -> & Dest & NE).
  apply andb_true_iff in Src as [Arg Loc]. destruct (locate _ _) as [src|] eqn:X; [|discriminate].
  pose proof (RootReturn.typed _ _ _ _ _ Program G Path) as Reads.
  destruct (Sites x root l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut ltac:(destruct Phase as [[_ P]|[R _]]; auto) Reads) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & State & Plan & Ctx & Member & Unique & Home & _ & Pos & Interior & Exit).
  unfold emitted in Pos,Interior,Exit. rewrite Act,address_code in Pos,Interior,Exit.
  refine (RootAdvance.position_run effect w md os a ge route c root Test sites _ rep (leaf root) x entry _ pc u _ _ _ Origins Site Inv Open Account Pos _ State ltac:(discriminate) _ Interior Exit).
  - rewrite <- (address_code (context x) (eb_label eb) idx d arg). apply assignment_stays. reflexivity.
  - intro E. apply app_eq_nil in E. exact (NE (proj1 E)).
  - destruct (RootPaths.frame _ _ _ _ _ _ _ _ Test Anchor (bounds_at _ _ _ _ _ _ _ _ State)) as (_ & Bounds & _).
    destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P0 & C0 & Body).
    change (Abi.lower_function (Abi.module_symbols md) (fn x) = Some pl) in P0. rewrite Plan in P0. injection P0 as <-.
    change (allocated_context (Abi.module_symbols md) (fn x) (lowered x) = Some rc) in C0. rewrite Ctx in C0. injection C0 as <-.
    set (pm := lo_place (layout_of md) (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    change (body pm (context x) entry st u) in Body. rewrite Pm in Body.
    assert (Free : frame_slots (allocated_placement (fn x) (lowered x) (context x)) (context x) entry u).
    { intros n k slot T H. exact (slots _ _ _ _ _ _ _ _ State _ _ n k slot Plan Ctx T H). }
    assert (Read : allowed (context x) (PacketTransfer.physical c) m u S64 src /\ exists cap,
      value_x ge (view pm st) P arg = Some (WPtr (mkPtr (read_input S64 src u) cap))).
    { destruct arg as [n|z|]; try discriminate.
      - cbn [arg_ok flight_arg_val] in Arg. apply andb_true_iff in Arg as [Kept Kind].
        destruct (flight_bits x _ entry u st Bounds Body Free m n P src Kept Kind X) as [Access Bits].
        split; [exact Access|].
        change (operand_reads pm st (Let d L Ptoi [Tmp n])) in Reads.
        rewrite <- Pm in Bits. destruct (Reads n P (or_introl eq_refl) ltac:(rewrite Pm; exact (temp_member _ _ _ Kind))) as (v & Get & Val & _).
        unfold read_temp in Val. destruct (st (pm_home pm n)) as [[addr| |]| |]; try discriminate.
        destruct (st (pm_lower pm n)) as [| |cap]; try discriminate. injection Val as <-.
        change (read_input S64 src u = addr) in Bits. subst addr. exists cap. unfold value_x. now rewrite Get.
      - injection X as <-. split; [exact I|exists CNone; reflexivity]. }
    destruct Read as [Access [cap Value]].
    refine (finish_trace md (PacketTransfer.physical c) entry a ge _ _ _ st locals cs _ locs rest j m fuel d L Ptoi [arg] u
      (read_input S64 src u) _ Skip Plan Ctx (or_introl (or_intror eq_refl)) Member Unique _ (input_range _ _ _) _ NE _).
    + specialize (Home Dest). unfold integer_destination in Home |- *. destruct (nm_find d _); [exact Home|].
      destruct Home as (off' & Slot & Place & [_ FreeSlot] & _). exists off'. split; [exact Slot|]. split; [exact Place|].
      apply slot_accessible; [exact Bounds|exact FreeSlot|exact (proj1 (body_frame _ _ _ _ _ Body))].
    + cbn -[value_x view lo_place]. unfold pm in Value. now rewrite Value.
    + unfold address_lines. eapply move_address; [exact X|exact Access].
Qed.
End Positions.
