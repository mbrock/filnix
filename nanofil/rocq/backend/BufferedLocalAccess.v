(** The interpreter and the processor store a local variable at different
    addresses. We show that a [[check]] in the interpreter covers the
    bytes that the processor reads or writes in its stack [[frame]].
    For pointers we also account for the shadow word. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Text Asm Plan Layout Regs Fuse EmitInst Emit Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64LoopGuard Amd64File Amd64AuditEffect Amd64Labels Amd64Compiled
  Amd64AuditCompiler Amd64AllocatedHome Amd64StaticUsesLines Amd64EmitListing Amd64LocalAccess
  Located LocatedAllocation LocatedTyped SelectRep SelectFile Gimso SelectFragment SelectCompare SelectAccessStep
  SelectStoreLine SelectDriver SelectSpill SelectLiteral SelectScalar SelectInv SelectMoves SelectLayout SelectCopy SelectWindows
  SelectLocalPrefix SelectLocalInit SelectLocalState SelectLocalWindow SelectLocalAccess SelectLocalForm
  SelectLocalPayload SelectLocalCheck SelectLocalBinding SelectLocalStore SelectAccessSource SelectLoadForm
  SelectLocalPair SelectLocalRead SelectLocalPointerStore
  SelectLoadLine SelectLoadResult SelectLoad SelectStoreForm SelectStore SelectLet SelectFootprint.
From Backend Require LocatedCuts SelectRuntime SelectForwardKeep.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

From Backend Require Import SelectLocalAccessRun RootReadWindow RootLocalStore RootLocalRead RootLocalPointerStore.
From Backend Require RootReturn RootReadFacts RootAdvance RootPaths RootCarry RootSaved PacketTransfer ProviderLoan AdapterExit RootSegment ArrivalSetup.

From Backend Require Import BufferedReadWindow BufferedLocalStore BufferedLocalRead BufferedLocalPointerStore.
From Backend Require BufferEntry OpenLocated Ledger.
Theorem local_access {how : BufferedOrigin.binding} {E : OpenIR.effect} w md os {rt} (a : addresses rt (output_lines os)) ge (route : routing a) :
  unique_labels (output_lines os) = true -> SelectRuntime.honest w rt -> force_pieces (module_code_allocated md) = Some os ->
  forall x c inner sites l pc u (rep : function_call -> lconfig -> nat -> machine -> Prop),
  BufferedOrigin.buffered c = true -> fam_local_access x = true -> site os md x l pc -> cuts os md pc = true ->
  BufferedBase.current w md os a how ge sites [] c inner l pc u -> OpenLocated.open_reached E md ge c l ->
  Ledger.account w (call_memory c) (lc_mem l) ->
  (forall next j v, (exists y, site os md y next j) -> BufferedBase.current w md os a how ge sites [] c inner next j v ->
    OpenLocated.open_reached E md ge c next -> Ledger.account w (call_memory c) (lc_mem next) -> rep c next j v) ->
  run_by route (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge (layout_of md) (cuts os md) rep c false l pc u.
Proof.
  intros Labels Honest Built x outer inner sites l pc u rep Adapter Ok Site Cut Inv OpenPath Account Leaf.
  pose proof (SelectRuntime.linked_origins _ _ Honest) as Origins.
  refine (ProviderLoan.transfer a route E (BufferedBase.checked E w ge) ge (layout_of md) outer
    (cuts os md) rep (cuts os md) (fun _ H => H) false l pc u _).
  set (mode := ProviderLoan.restricted a route). set (c := PacketTransfer.physical outer).
  destruct (local_site _ _ _ Built Ok) as (ord & eb & k & idx & id & off & n & r & al & ac & obj & size & Act & Scalar & Empty & Original & Member & Found & Params & Pass & Limit & Fits).
  destruct (instruction_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ Built Act Empty Site Inv)
    as (s & st & locals & cs & b & pre & g & post & extra & rest & m & fuel & -> & -> & (_ & _ & Neg & _) & Active & B & Aligned & Prefix & Pick & One & Extra & Body & Here & Inside & Boundary & Next).
  change (fuel < 0) in Neg.
  destruct (original_interval false _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
  destruct (local_interval _ _ _ _ _ _ _ _ _ Scalar All Chunk) as (q & raw & lead & gap & trail & Code & Shape & Lead & Gap & Trail).
  set (locs := trail ++ extra). assert (Skip : prepared_insts locs = []) by (unfold prepared_insts,locs in *; now rewrite flat_map_app,Trail,Extra).
  set (ins := lead ++ Let q A (CheckLocal id off n r al) [] :: gap ++ raw :: locs ++ rest).
  assert (Source : source g ++ extra ++ rest = ins) by (unfold ins,locs; rewrite Code,<- !app_assoc; cbn [app]; now rewrite <- !app_assoc).
  rewrite Source in Active,Body,Inv,OpenPath,Account |- *.
  destruct (item_facts _ _ (proj1 Site)) as (At & _ & Plan & Ctx & _). apply nth_error_In in At. apply nth_error_In in B.
  pose proof Inv as [Facts Outside Origin Program Path Replay Back Anchor _ _ Roots Live Bank].
  pose proof (BufferedBase.start _ _ _ _ how _ _ _ Adapter Facts Anchor) as Setup.
  pose proof (BufferedBase.public _ _ _ _ Setup) as Ready.
  pose proof (proj1 (FixedPublic.inputs _ _ _ _ (proj1 Program) Facts)) as Caller.
  pose proof Program as (Valid & Plain & Reads & Env).
  destruct (declared w md outer (fn x) _ _ st locals cs b (flat_map source pre) lead _ m fuel u q id off n r al size s
    Live Member B Body Lead Plan Ctx (here _ _ _ _ _ _ _ _ Active)) as (Layout & base & Lookup & Installed).
  assert (Has : local_objects (fn x) <> []) by (intro Bad; now rewrite Bad in Member).
  assert (Start : declarations ins = []).
  { unfold ins in Body |- *. rewrite (skip_declarations _ _ Lead). rewrite app_assoc in Body.
    exact (past_prefix _ _ _ _ _ (proj1 (proj2 (proj2 (Live Has)))) B Body ltac:(intros; reflexivity)). }
  assert (End : declarations rest = []).
  { unfold ins,declarations in Start. rewrite flat_map_app in Start. apply app_eq_nil in Start as [_ Start].
    cbn [flat_map app] in Start. rewrite flat_map_app in Start. apply app_eq_nil in Start as [_ Start].
    cbn [flat_map] in Start. apply app_eq_nil in Start as [_ Start]. rewrite flat_map_app in Start. now apply app_eq_nil in Start. }
  assert (Q : In (q,A) (function_temps (fn x))).
  { apply in_or_app. right. apply in_flat_map. exists b. split; [exact B|]. apply in_or_app. right.
    apply in_flat_map. exists (Let q A (CheckLocal id off n r al) []). split; [|now left].
    rewrite Body. apply in_or_app. right. unfold ins. apply in_or_app. right. now left. }
  set (lo := layout_of md). set (pm := lo_place lo (fn x)).
  assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  pose proof (here _ _ _ _ _ _ _ _ Active) as Rep.
  destruct (BufferedFrame.frame _ _ _ _ _ _ _ _ _ Anchor (bounds_at _ _ _ _ _ _ _ _ Active)) as (Bounds & _).
  assert (Image : body pm (context x) s st u).
  { destruct Rep as (pl & rc & P & R & Image). cbn [at_inst lc_frame lf_fn lf_store] in P,R,Image.
    rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-. exact Image. }
  pose proof Installed as (_ & _ & _ & Region & _ & o & root & Find & Size & Root & _).
  rewrite Found in Find. injection Find as <-.
  assert (Storage : storage (context x) id = Some (obj,root)) by (unfold storage; now rewrite Found,Root).
  destruct (access_lines x n r al ac (eb_label eb) (decimal idx) q raw Scalar Shape) as (Nonempty & z & Width & Cases).
  assert (Canon : LocatedMemory.canonical_memory m).
  { destruct (SelectLiveness.reached_live_member _ _ _ _ Valid Plain Reads Env Caller Path)
      as (state & Rel & _ & ticks & init & first & (fr & tmp & Frame & Load & -> & _) & Steps).
    assert (Eq : m = c_mem state) by (inversion Rel; reflexivity).
    rewrite Eq. pose proof (proj1 (proj2 (FixedPublic.inputs _ _ _ _ (proj1 Program) Facts))) as Bytes. destruct Env as [_ Env].
    change (LocatedMemory.canonical_memory (c_mem (mkConfig fr [] (call_memory outer) ticks))) in Bytes.
    clear -Steps Bytes Env. induction Steps; auto. destruct H as [src dst S|src site xs o mem e At Args Safe Bind].
    - eapply LocatedMemory.memory_step; eassumption.
    - exact (LinkedIR.bytes_ok _ _ _ _ Safe). }
  destruct (payload _ _ _ _ _ _ _ _ _ _ _ _ _ r _ _ c Installed Layout Found (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx)
    Bounds (proj1 (body_frame _ _ _ _ _ Image)) Canon Params ltac:(now rewrite <- Size) Width)
    as (Allowed & Addr & Access & Owned & Data).
  pose proof (proj1 (local_pass_spec _ _ _ _ Params) Pass) as Range.
  destruct Range as (Low & High & Align). rewrite Size in High.
  assert (Exact : raw_address (Values.addr base+off) 0 = Values.addr base+off).
  { destruct (proj1 Replay _ _ Region) as [Lo Hi]. cbn [r_end] in Hi. unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small.
    destruct Params as (_ & Pos & _). lia. }
  destruct (checked_local ge md (fn x) _ _ st locals cs (b_label b) gap (raw::locs ++ rest) (b_jump b) m fuel q id off n r al base
    Valid At Pm Q Gap Lookup Allowed) as (last & Checked & Ghost & Word).
  set (curr := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
  set (before := cursor (fn x) last locals cs (b_label b) (raw::locs ++ rest) (b_jump b) m fuel).
  assert (Run : local_path ge lo [] curr before).
  { eapply rt_trans; [|exact Checked]. now apply local_locations. }
  set (lines := local_check (rc_cx (context x)) (eb_label eb) (decimal idx) id off (mkKind n (rights_write r) al)).
  set (tail := rlocal_raw_access (context x) (eb_label eb) (decimal idx) ac) in *.
  assert (Eq : emitted x = lines ++ tail) by (unfold emitted; now rewrite Act).
  rewrite Eq in Here,Inside,Boundary,Next. rewrite length_app,Nat.add_assoc in Inside,Boundary,Next.
  pose proof (BufferedLet.typed w md ge outer before how Program Facts) as Typed.
  assert (AtRaw : located_operands lo before).
  { apply Typed. destruct Path as (ticks & init & first & Negative & StartPath & Reach).
    exists ticks,init,first. split; [exact Negative|]. split; [exact StartPath|].
    eapply SelectLiveness.append_core; [exact Reach|exact (local_run _ _ _ _ _ Run)]. }
  pose proof (ex_intro (fun pc => BufferedBase.current w md os a how ge sites [] outer inner curr pc u) (start os x) Inv) as StartInv.
  refine (check_segment_by a c lo curr mode ge _ _ (start os x) u _ _ _ _ obj off n r al tail Found Pass Limit _ Fits Labels Here _ _).
  - destruct Params as (_ & _ & H). lia.
  - intros i Range. fold lines in Range. apply Inside. destruct tail; [contradiction|cbn [length]; lia].
  - intros v Same Address Shadow Placed. fold lines in Placed |- *. rewrite Addr in Address.
    destruct Cases as [(d & cls & t & -> & Lines & Load & DI & DH & Dst)|[(width & d & cls & -> & Lines & -> & Store & Class & Home)|Pair]];
      try rewrite Lines in Placed,Inside,Boundary,Next.
    + assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
      rewrite <- Inventory in DI.
      assert (HD : integer_destination pm (context x) c s m u d).
      { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
        apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Image))].
        eapply (slots _ _ _ _ _ _ _ _ Active _ _ d cls ofs Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
      refine (payload_segment_by md a mode ge _ _ c s (fn x) _ _ st last locals cs (b_label b) ins locs rest (b_jump b)
        m fuel u v (Values.addr base+off) (Obj base) n r al q (Values.addr base+off) 0 d t cls z _ Plan Ctx Load HD DI _ Rep (proj1 Same) (proj1 (proj2 Same))
        (fun s => preserve_body _ _ _ _ _ _ Same) _ Width Allowed Skip (local_run _ _ _ _ _ Run) Ghost Word Exact Placed _ _).
      * intros j J. change (In (d,j) (pm_temps pm)) in J. rewrite Inventory in DI,J.
        exact (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ Valid At) J DI).
      * unfold readable. rewrite Address. split; [left; intros; apply Owned|now split].
      * intros I. apply Inside. lia.
      * intros next final More [_ [out ->]] State Effect Step.
        destruct Boundary as [Boundary Begin]. rewrite Boundary. apply local_leaf.
        unfold ProviderLoan.next. rewrite Boundary. apply RootSegment.local_leaf.
        pose proof (RootReadFacts.prefix _ _ _ _ _ _ _ _ _ Program Caller Path Run Step Effect eq_refl
          ltac:(change (declarations rest = declarations ins); congruence)) as Full.
        destruct (BufferedAdvance.advance E w md os a ge (FixedAnchor.tail w md os a how) how outer inner Adapter sites s _ u _ final _ _ Origins Inv OpenPath Active At
          ltac:(discriminate) State Full ltac:(split; [reflexivity|]; split; [intro Bad; now elim (Has Bad)|]; split; [exact Neg|discriminate]) Begin) as [Now Later].
        apply Leaf; [now apply Next|exact Now|exact Later|exact Account].
    + refine (store_local_by w md os a mode ge outer inner sites _ s (fn x) _ _ st last locals cs (b_label b) ins locs rest (b_jump b) m fuel u v q id size base obj root off d width cls z _ n al
        Plan Ctx Origins At Pm Store Class _ Image Same Address Access _ Width Allowed Skip Run Ghost AtRaw Word Exact Start End Member Lookup Layout Storage Installed Low High Neg Active
        Adapter StartInv OpenPath Account Placed _ Boundary _ _).
      * apply (store_home x pm c s u cls d Pm Bounds Home). intros name src ofs Temp Place.
        eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [at_inst lc_frame lf_fn]; rewrite <- Pm; [exact Temp|now left].
      * left. intros; apply Owned.
      * intros i I. apply Inside. lia.
      * intros. now apply Next.
      * intros. unfold ProviderLoan.next. rewrite (proj1 Boundary). apply RootSegment.local_leaf,Leaf; assumption.
    + destruct Pair as (-> & -> & -> & Framed & Pair).
      assert (Test : local_pass off size 8 8 = true) by now rewrite <- Size.
      destruct (pair_slots _ _ _ _ _ _ _ _ _ _ Layout Storage (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) Params Test) as [_ Slot].
      destruct (shadow_access _ _ _ m _ _ _ Bounds Slot (proj1 (body_frame _ _ _ _ _ Image))) as (Target & Aux & Priv).
      rewrite Target in Shadow.
      destruct Pair as [(d & -> & -> & Lines & Home)|(src & -> & -> & Lines & Home)]; rewrite Lines in Nonempty,Placed,Inside,Boundary,Next.
      * refine (read_local_by w md os a mode ge outer inner sites _ s x st last locals cs (b_label b) lead gap locs rest (b_jump b) m fuel u v q id size base obj root off d _
          Plan Ctx Origins At Pm Home Image Same Address Shadow Access Aux (fun t => Owned t Read) (Priv v Read) Data Allowed Lead Gap Skip Run Ghost Word Exact
          Q Start End Member Lookup Layout Storage Framed Test Params Neg Active
          Adapter StartInv OpenPath Account Placed _ Boundary _ _).
        -- intros i I. apply Inside. lia.
        -- intros. now apply Next.
        -- intros. unfold ProviderLoan.next. rewrite (proj1 Boundary). apply RootSegment.local_leaf,Leaf; assumption.
      * refine (write_local_by w md os a mode ge outer inner sites _ s x st last locals cs (b_label b) ins locs rest (b_jump b) m fuel u v q id size base obj root off src _
          Plan Ctx Origins At Pm Home Image Same Slot Address Shadow Access Aux (fun t => Owned t Write) (fun t => Priv t Write) Allowed Skip Run Ghost AtRaw Word Exact
          Start End Member Lookup Layout Storage Installed Low High Align Neg Active
          Adapter StartInv OpenPath Account Nonempty Placed _ Boundary _ _).
        -- intros i I. apply Inside. lia.
        -- intros. now apply Next.
        -- intros. unfold ProviderLoan.next. rewrite (proj1 Boundary). apply RootSegment.local_leaf,Leaf; assumption.
Qed.
