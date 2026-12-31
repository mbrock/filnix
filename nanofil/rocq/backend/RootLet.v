(** A scalar instruction reads the private [[frame]] but advances the
    public IR path. We recover its operands before following the lines
    that write the result and move to the next cut. *)
From Stdlib Require Import List String ZArith Relations Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Ops Semantics Dominance.
From Backend Require Import Asm Plan Layout Emit EmitOps Regs Amd64Word Amd64Machine
  Amd64Step Amd64Memory Amd64Asm Amd64Flow Amd64Procedure Amd64AuditDecode Amd64AuditDecodeProof
  Amd64AllocatedHome Amd64StaticUsesLines Amd64ProcedureLoop Amd64File Located
  LocatedAllocation Gimso SelectRep SelectFile SelectFragment SelectMoves SelectFlight SelectDriver
  Amd64AuditCompiler Amd64Compiled SelectLayout SelectInv SelectLet SelectWindows Fuse LocatedTyped LocatedNeed Amd64Survives.
From Backend Require Import SelectRouting SelectLetRoute.
From Backend Require RegsProof LocatedCuts LocatedLive Amd64EmitFusion.
From Nanofil Require Validate.
From Backend Require Import SelectCompare SelectTerms.
From Backend Require RootCut RootReturn PacketTransfer Ledger OpenLocated.
From Backend Require Import RootAdvance.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section Sites.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (outputs : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines outputs)) (ge : genv).

Definition let_sites_by (route : routing a) accept (use : op -> class -> list value -> name -> class -> Prop) := forall x c l pc u ord eb off idx d k o args,
  action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
  accept (context x) d k o args = true -> site outputs md x l pc -> cuts outputs md pc = true ->
  (phase w md outputs a c l pc u \/ resume_suffix md outputs pc) -> located_operands (layout_of md) l ->
  let f := fn x in let rc := context x in let pm := lo_place (layout_of md) f in
  exists entry, exists st locals cs locs rest j m fuel,
    l = cursor f st locals cs (eb_label eb) (Let d k o args::locs ++ rest) j m fuel /\ prepared_insts locs = [] /\
    active_frame w md outputs a c entry l u /\
    Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) /\
    allocated_context (Abi.module_symbols md) f (lowered x) = Some rc /\
    In (d,k) (pm_temps pm) /\ (forall t, In (d,t) (pm_temps pm) -> t = k) /\
    (has_location rc d = true ->  integer_destination pm rc c entry m u d) /\
    (forall n t, use o k args n t -> has_location rc n = true ->
      integer_input ge pm rc c entry m st u n t) /\
    boundaries md outputs ge x l pc (emitted x) (after_let f locals cs (eb_label eb) rest j m fuel).

(** When the compiler omits an instruction, the processor has no work
    to do for it. After writing the result we skip these instructions
    to find where the next group starts. *)
Lemma home_sites_by (route : routing a) accept use : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true ->
    scalar_class k /\ (forall f, Validate.valid_inst md (Validate.temp_defs f) (Let d k o args) = true ->
      forall n j, use o k args n j -> In (Tmp n) args /\ exists t, In (n,t) (function_temps f) /\ readable_as t j) /\
      resumes outputs md x = []) -> let_sites_by route accept use.
Proof.
  intros V Plain Keep Built Form x c l pc u ord eb off idx d k o args Act Ok (X & Fn & List & Match) Cut Phase Typed f rc pm.
  destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as (Kind & Args & Empty).
  unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start outputs x /\ instruction_at x ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  destruct Phase as [Phase|Resume].
  2: { subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound outputs md _ _ R).
       destruct (file_apart outputs md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia. }
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry State] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. subst f rc pm. destruct l as [[f st locals doom pt] cs m fuel].
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ State) as Rep.
    pose proof (bounds_at _ _ _ _ _ _ _ _ State) as Bounds.
    pose proof (instruction_position outputs _ _ _ _ _ _ Act Site) as Pos.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & Shape).
    assert (Src : SelectLayout.source g = [Let d k o args]) by (destruct Kind as [[->| ->]|[->| ->]]; exact Shape).
    pose proof Aligned as (Name & _ & Body & Ops & _).
    destruct (item_facts _ _ X) as (At & _ & P & C & _). apply nth_error_In in At.
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site outputs md x X List ord b eb (pre ++ [g]) post B E Next)
      as (Cut' & locs & rest & Tail & Skip & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Src,Tail,Name in Point. cbn [app] in Point. subst pt.
    assert (End : (start outputs x + List.length (emitted x))%nat =
      (S (List.length (before_block outputs (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (I : In (Let d k o args) (b_insts b)).
    { rewrite Body,flat_map_app. apply in_or_app. left. apply in_or_app. right. cbn [flat_map]. rewrite Src. now left. }
    assert (Chosen : In (EPlain idx (PInst (FPlain (Let d k o args)))) (eb_insts eb)).
    { rewrite Ops,flat_map_app. apply in_or_app. right. cbn [flat_map]. rewrite Pick. now left. }
    apply nth_error_In in B,E.
    assert (D : In (d,k) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
      apply in_flat_map. exists (Let d k o args). split; [exact I|now left]. }
    exists entry,st,locals,cs,locs,rest,(b_jump b),m,fuel. split; [reflexivity|]. split; [exact Skip|].
    split; [exact State|]. split; [exact P|]. split; [exact C|]. unfold layout_of. rewrite allocated_inventory.
    split; [exact D|]. split.
    + intros t T. exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V At) T D).
    + split.
      * assert (Kept : In d (materialized (fn x) (allocated_blocks (lowered x)))).
        { apply in_or_app. right. apply in_flat_map. exists eb. split; [exact E|]. apply in_or_app. right.
          apply in_flat_map. eexists. split; [exact Chosen|now left]. }
        pose proof (scalar_home _ _ _ _ _ _ V At P C D Kind Kept) as Home.
        unfold has_location,integer_destination. destruct (nm_find d _) as [r|] eqn:Reg.
        { intros _. split; [exact Home|exact (saved_destination _ _ _ _ _ _ C Reg)]. }
        destruct (slot _ _) as [off'|] eqn:Place; [|discriminate]. intros _.
        specialize (Home off' eq_refl). exists off'. split; [reflexivity|]. split; [exact Home|].
        cbn [layout_of allocated_layout lo_place] in Home. unfold function_placement in Home. rewrite P,C in Home.
        apply slot_accessible; [exact Bounds|exact (slots _ _ _ _ _ _ _ _ State _ _ d k off' P C D (or_introl (eq_sym Home)))|].
        destruct Rep as (p & ctx & _ & _ & Body'). exact (proj1 (body_frame _ _ _ _ _ Body')).
      * split.
        -- intros n width Use. destruct (LocatedLive.facts _ _ V At) as (_ & _ & _ & _ & _ & _ & Blocks).
           apply forallb_forall with (x:=b) in Blocks; [|exact B]. unfold Validate.valid_block in Blocks.
           repeat rewrite andb_true_iff in Blocks. destruct Blocks as [[[_ Insts] _] _].
           apply forallb_forall with (x:=Let d k o args) in Insts; [|exact I].
           destruct (Args _ Insts n width Use) as (InArgs & t & Def & K).
           (intros Loc; eapply read_home); [exact V|exact Plain|exact Keep|exact At|exact P|exact C|exact E|exact Chosen|
             apply Amd64EmitFusion.value_names; exact InArgs|exact Def|exact K|exact Bounds|exact Rep|exact Typed|exact Loc|].
           intros _ name ty off' InT Home. cbn [layout_of allocated_layout lo_place] in InT,Home. unfold function_placement in InT,Home. rewrite P,C in InT,Home. exact (slots _ _ _ _ _ _ _ _ State _ _ name ty off' P C InT (or_introl (eq_sym Home))).
        -- split; [exact Pos|]. split.
           ++ intros j Range. apply (window_interior outputs md x (start outputs x) j Built X (Nat.le_refl _)).
              unfold window. rewrite Empty,Nat.sub_diag. exact Range.
           ++ intros dst next j _ [-> [st' ->]] Dest. cbn [destination] in Dest. subst j. rewrite End.
              split; [exact Cut'|]. split; [apply Site'; [reflexivity|now rewrite Name]|].
              split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound outputs md _ _ R).
    destruct (file_apart outputs md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Lemma integer_sites_by (route : routing a) accept : validated md -> plain_module md -> no_dropped_reads md ->
  force_pieces (module_code_allocated md) = Some outputs ->
  (forall x ord eb off idx d k o args,
    action x = Instruction ord eb off (EPlain idx (PInst (FPlain (Let d k o args)))) ->
    accept (context x) d k o args = true ->
    (k = W \/ k = L) /\ integer_args md d k o args /\ resumes outputs md x = []) -> let_sites_by route accept uniform_use.
Proof.
  intros V Plain Keep Built Form. apply (home_sites_by route _ _ V Plain Keep Built).
  intros x ord eb off idx d k o args Act Ok. destruct (Form _ _ _ _ _ _ _ _ _ Act Ok) as (Kind & Args & Empty).
  split; [now left|]. split; [|exact Empty]. intros f Valid n j [Use ->]. split; [exact Use|now apply (Args f Valid)].
Qed.

Definition handles (result : FileCall.exit_contract) (route : routing a) fam :=
  SelectRuntime.origin_links w rt -> forall x c inner sites l pc u (rep : function_call -> lconfig -> nat -> machine -> Prop),
  PacketRoot.adapter c = true -> fam x = true -> site outputs md x l pc -> cuts outputs md pc = true ->
  RootCut.current w md outputs a ge true sites [] c inner l pc u -> OpenLocated.open_reached OutsideStep md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  (forall next j v, (exists y, site outputs md y next j) -> RootCut.current w md outputs a ge true sites [] c inner next j v ->
    OpenLocated.open_reached OutsideStep md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) ->
  run_by route (OutsideStep:=OutsideStep) BufferEntry.owned result ge (layout_of md) (cuts outputs md) rep c false l pc u.

Lemma run_let_by {result : FileCall.exit_contract} (route : routing a) accept :
  (forall x, let_family accept x = true -> stays_on route (emitted x)) ->
  let_sites_by route accept uniform_use ->
  (forall (contract : FileCall.exit_contract) c entry pl rc idx f st locals cs b locs rest j m fuel d k o args u,
    let sy := Abi.module_symbols md in let lo := layout_of md in let pm := lo_place lo f in
    prepared_insts locs = [] -> accept rc d k o args = true -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    In (d,k) (pm_temps pm) -> (forall t, In (d,t) (pm_temps pm) -> t = k) ->
    (forall r, nm_find d (rc_reg rc) = Some r -> pm_home pm d = HReg r /\
       (In r callee_saved_hregs -> exists off, In (r,off) (rc_saves rc))) ->
    (forall t, In (Tmp t) args -> forall r, nm_find t (rc_reg rc) = Some r ->
      value_x ge (view pm st) (operand_class o k) (Tmp t) = Some (WInt (get_reg (integer_size (operand_class o k)) (home_register r) u))) ->
    let i := Let d k o args in let lines := reinst_lines rc b (EPlain idx (PInst (FPlain i))) in
    lines <> [] /\ private_impl contract md c entry a ge lo lines
      (cursor f st locals cs b (i::locs ++ rest) j m fuel) u (after_let f locals cs b rest j m fuel)) ->
  handles result route (let_family accept).
Proof.
  intros Stay Sites Local Origins x c inner sites l pc u rep test Ok Site Cut Inv Reach Account Leaf. specialize (Stay x Ok). unfold let_family in Ok.
  destruct (action x) as [| |ord eb off ei| |] eqn:Act; try discriminate.
  destruct ei as [idx pi|]; try discriminate. destruct pi as [fi|]; try discriminate.
  destruct fi as [i| | |]; try discriminate. destruct i as [d k o args| | | | | | | | | |]; try discriminate.
  pose proof Inv as [Ready _ _ Program Path _ _ _ _ Phase _ _ _].
  pose proof (ImageOrigin.initial _ _ _ Ready) as G. unfold ImageOrigin.source in G. rewrite test in G.
  assert (Here : phase w md outputs a inner l pc u \/ resume_suffix md outputs pc)
    by (destruct Phase as [[_ P]|[R _]]; auto).
  destruct (Sites x inner l pc u _ _ _ _ _ _ _ _ Act Ok Site Cut Here (RootReturn.typed w md ge c l Program G Path)) as
    (entry & st & locals & cs & locs & rest & j & m & fuel & -> & Skip & Rep & Plan & Context & Member & Unique & Home & Input & Pos & Interior & Exit).
  unfold emitted in Stay,Pos,Interior,Exit. rewrite Act in Stay,Pos,Interior,Exit.
  destruct (Local (fun _ => result c) (PacketTransfer.physical c) entry _ _ idx _ st locals cs (eb_label eb) locs rest j m fuel _ _ _ _ u Skip Ok Plan Context Member Unique
    ltac:(intros r Reg; unfold has_location,integer_destination in Home; rewrite Reg in Home; apply Home; reflexivity)
    ltac:(intros n Use r Reg; specialize (Input n _ (conj Use eq_refl)); unfold has_location,integer_input in Input;
      rewrite Reg in Input; apply Input; reflexivity))
    as (Nonempty & Impl).
  exact (position_run OutsideStep w md outputs a ge route c inner test sites result rep Leaf x entry _ pc u _ _ Stay Origins Site Inv Reach Account Pos Nonempty Rep ltac:(discriminate) Impl Interior Exit).
Qed.
End Sites.
Print Assumptions run_let_by.
