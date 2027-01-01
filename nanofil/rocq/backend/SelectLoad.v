(** A load can overwrite the register that held the pointer. To see
    why the read was safe, we look up the pointer before the processor
    checks it. We then follow the code until it reports an error or
    puts the value in its register or frame slot. *)

From Stdlib Require Import String List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawLoad Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoadSegment SelectLet SelectCompare SelectFootprint SelectInv.
From Backend Require LocatedCuts LocatedFrameDemand SelectPollPath SelectPair SelectOffset.
From Backend Require Import SelectSpill SelectAccessStep.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Section CallerMode.
Context {allow_locals : bool}.

Lemma load_destination sy x pm c entry m u d :
  allocated_context sy (fn x) (lowered x) = Some (context x) ->
  pm = allocated_placement (fn x) (lowered x) (context x) -> kept x d = true -> has_location (context x) d = true ->
  (forall e, pm_home pm d = HSlot e -> slot_access (context x) c entry m u e S64 Write) ->
  integer_destination pm (context x) c entry m u d.
Proof.
  intros Ctx -> Kept Place Slots. unfold has_location in Place. unfold integer_destination.
  cbn [allocated_placement pm_home] in Slots |- *. unfold temp_home,key_pm_loc in Slots |- *.
  unfold kept in Kept. rewrite Kept in Slots |- *. destruct (nm_find d _) as [r|] eqn:Reg.
  - split; [reflexivity|exact (saved_destination _ _ _ _ _ _ Ctx Reg)].
  - destruct (slot _ _) as [e|]; [|discriminate]. exists e. split; [reflexivity|]. split; [reflexivity|now apply Slots].
Qed.

Lemma temp_member x n k : temp x n k = true -> In (n,k) (function_temps (fn x)).
Proof.
  unfold temp. rewrite existsb_exists. intros ([y j] & Member & Test).
  rewrite andb_true_iff, name_eqb_true in Test. destruct Test as [-> Eq].
  assert (k = j) by (destruct k,j; reflexivity || discriminate). now subst j.
Qed.

(** The collector and the failure reporter both need the donor's
    slot. The register that supplies the address does not determine
    which object the check may access. *)
Lemma donor_home x pm p donor ptr delta gap q side n r al prior rest b j slotP :
  pm = allocated_placement (fn x) (lowered x) (context x) ->
  (donor = p \/ supplies_lower x p donor delta) -> folded pm p ptr delta ->
  In (p,P) (pm_temps pm) -> pm_lower pm p = HSlot slotP ->
  slot (rc_cx (context x)) (KLower (KTmp p)) = Some slotP ->
  let uses := next_uses (Exec b (prefix_code_from p donor ptr delta gap
    (original_guard q ptr side n r al prior :: rest)) j) in
  In p uses /\ In donor uses /\ (delta = None -> donor = p) /\ In (donor,P) (pm_temps pm) /\
  exists off, pm_lower pm donor = HSlot off /\ slot (rc_cx (context x)) (KLower (KTmp donor)) = Some off.
Proof.
  intros Pm Supply Fold Member Home Slot uses.
  assert (Direct : delta = None -> donor = p) by (intros ->; destruct Supply; assumption).
  split.
  { destruct Supply as [->|Supply]; [now apply (checked_use pm)|].
    destruct delta as [[[] y]|]; [now left|now left| |]; cbn [supplies_lower] in Supply; subst donor;
      exact (checked_use pm p ptr _ gap q side n r al prior rest b j Fold). }
  split; [now apply (donor_use pm)|]. split; [exact Direct|].
  assert (H : donor = p \/ donor_ok x donor = true).
  { destruct Supply as [->|H]; [now left|]. destruct delta as [[[] y]|]; [right|right|left|left]; exact H. }
  destruct H as [->|H]; [split; [exact Member|now exists slotP]|].
  unfold donor_ok in H. rewrite !andb_true_iff in H. destruct H as [[T K] S].
  destruct (slot (rc_cx (context x)) (KLower (KTmp donor))) as [off|] eqn:At; [|discriminate].
  rewrite Pm. split; [now apply temp_member|].
  exists off. split; [|reflexivity]. cbn [allocated_placement pm_lower].
  unfold lower_home,key_pm_loc. unfold kept in K. now rewrite K,At.
Qed.

Lemma donor_value pm st donor :
  (exists v, lookup donor (view pm st) = Some v /\ read_temp pm st donor P = Some v /\ word_at_class P v = Some v) ->
  exists a cap, lookup donor (view pm st) = Some (WPtr (mkPtr a cap)) /\
    st (pm_lower pm donor) = CCap cap /\ read_temp pm st donor P = Some (WPtr (mkPtr a cap)).
Proof.
  intros (v & Lookup & Read & _). unfold read_temp in Read |- *.
  destruct (st (pm_home pm donor)) as [[a| |]| |]; try discriminate.
  destruct (st (pm_lower pm donor)) as [| |cap]; try discriminate.
  injection Read as <-. exists a,cap. now repeat split.
Qed.

Lemma kind_member x n r al : has_kind x n r al = true ->
  In (mkKind n (rights_write r) al) (access_check_kinds (pl_blocks (lowered x))).
Proof.
  unfold has_kind. rewrite existsb_exists. intros ([sz wr align] & Member & Test).
  cbn [ck_size ck_write ck_align] in Test. rewrite !andb_true_iff, !Z.eqb_eq, Bool.eqb_true_iff in Test.
  destruct Test as [[-> ->] ->]. exact Member.
Qed.

(** The address register and root slot describe the same pointer
    that the located instruction reads, relative to the active frame. *)
Lemma read_pointer pm rc s st u p src off :
  In (p,P) (pm_temps pm) -> pm_home pm p = HReg src -> pm_lower pm p = HSlot off ->
  body pm rc s st u -> (exists v, lookup p (view pm st) = Some v /\ read_temp pm st p P = Some v /\ word_at_class P v = Some v) ->
  exists cap, lookup p (view pm st) = Some (WPtr (mkPtr (get_reg S64 (home_register src) u) cap)) /\
    st (pm_lower pm p) = CCap cap /\ read_temp pm st p P = Some (WPtr (mkPtr (get_reg S64 (home_register src) u) cap)).
Proof.
  intros Member Home Lower [Homes [BP _]] (v & Lookup & Read & _).
  destruct (Homes p P (HReg src) Member (or_introl (eq_sym Home))) as [_ Addr].
  pose proof Read as Exact. unfold read_temp in Read. rewrite Home,Lower in Read. rewrite Lower.
  destruct (st (HReg src)) as [[x| |]| |]; try discriminate.
  destruct (st (HSlot off)) as [| |cap]; try discriminate. injection Read as <-.
  exists cap. rewrite (Addr : get_reg S64 (home_register src) u = x). auto.
Qed.

Definition index_at rc c u delta amount := match delta with
  | None => amount = 0
  | Some (sub,y) => exists arg num, amount = displacement_of sub num /\
      locate rc y = Some arg /\ (forall m, allowed rc c m u S64 arg) /\
      read_input S64 arg u = wrap S64 num
  end.

(** The emitter uses an effective address instruction when both
    operands fit. Otherwise it adds the index to a copy of the base.
    The integer addition proof accounts for both possible slot reads. *)
Lemma indexed_address {rt code} (a : addresses rt code) c lo l rc p y amount u src :
  base_ok rc p (Some y) = true -> index_at rc c u (Some y) amount ->
  locate rc (Tmp p) = Some src -> allowed rc c (lc_mem l) u S64 src ->
  address_run a c lo l u rc p (Some y) (raw_address (index_base (Some y) (read_input S64 src u)) amount).
Proof.
  destruct y as [sub y]. intros Base (arg & num & -> & Loc & Perm & Value) Source Allow.
  unfold base_ok in Base. rewrite Source,Loc in Base. apply andb_true_iff in Base as [_ Test].
  pose proof (SelectOffset.offset_trace a c lo l rc sub
    (FAddress (Tmp p)) (FValue y) None src arg u Source Loc Allow (Perm _) Test) as Run.
  destruct sub.
  - change (address_run a c lo l u rc p (Some (SelectOffset.Increase,y)) (wrap S64 (read_input S64 src u + read_input S64 arg u))) in Run.
    rewrite Value,wrap_add_r in Run. exact Run.
  - change (address_run a c lo l u rc p (Some (SelectOffset.Decrease,y)) (wrap S64 (read_input S64 src u - read_input S64 arg u))) in Run.
    rewrite Value,wrap_sub_r in Run. exact Run.
  - pose proof (SelectOffset.move_address a c lo l rc y arg None u Loc (Perm _)) as Copy.
    rewrite Value in Copy. unfold raw_address. cbn [index_base displacement_of]. rewrite Z.add_0_l. exact Copy.
Qed.

(** When the register allocator spills a pointer, the processor reads
    its address and its [[lower]] from separate slots. We justify the
    address read here, before the check reads the lower. *)
Lemma read_base {rt code} (a : addresses rt code) c lo x pm s st u p off delta amount :
  let rc := context x in
  pm = allocated_placement (fn x) (lowered x) rc -> kept x p = true -> base_ok rc p delta = true ->
  In (p,P) (pm_temps pm) -> pm_lower pm p = HSlot off -> body pm rc s st u ->
  (exists v, lookup p (view pm st) = Some v /\ read_temp pm st p P = Some v /\ word_at_class P v = Some v) ->
  index_at rc c u delta amount -> within c s -> (forall d, pm_home pm p = HSlot d -> slot_ok rc s u d) ->
  exists addr cap, lookup p (view pm st) = Some (WPtr (mkPtr addr cap)) /\
    st (pm_lower pm p) = CCap cap /\ read_temp pm st p P = Some (WPtr (mkPtr addr cap)) /\
    raw_address addr 0 = addr /\ forall l, address_run a c lo l u rc p delta (raw_address (index_base delta addr) amount).
Proof.
  intros rc Pm Kept Base Member Lower Body Operand Index Bounds Slots.
  pose proof (f_equal (fun q => pm_home q p) Pm) as Home.
  cbn [allocated_placement pm_home] in Home. unfold temp_home,key_pm_loc in Home.
  unfold kept in Kept. rewrite Kept in Home. destruct (nm_find p (rc_reg rc)) as [r|] eqn:Reg.
  - destruct (read_pointer _ _ _ _ _ _ _ _ Member Home Lower Body Operand) as (cap & Lookup & Cell & Bits).
    eexists _,cap. split; [exact Lookup|]. split; [exact Cell|]. split; [exact Bits|]. split.
    + unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small,get_reg_range.
    + intro l. destruct delta as [y|]; [|change (amount = 0) in Index; subst amount; now apply address_move].
      apply (indexed_address a c lo l rc p y amount u (FromReg r) Base Index); [unfold locate; now rewrite Reg|exact I].
  - pose proof (proj1 (andb_true_iff _ _) Base) as [Loc _]. unfold has_location in Loc. rewrite Reg in Loc.
    destruct (slot (rc_cx rc) (KTmp p)) as [d|] eqn:Slot; [|discriminate].
    change (pm_home pm p = HSlot d) in Home.
    destruct Operand as (v & Lookup & Read & _). pose proof Read as Bits.
    destruct Body as [Homes [BP _]]. destruct (Homes p P (HSlot d) Member (or_introl (eq_sym Home))) as (_ & _ & _ & Enc).
    unfold read_temp in Read. rewrite Home,Lower in Read. rewrite Lower.
    destruct (st (HSlot d)) as [[z| |]| |]; try discriminate.
    destruct (st (HSlot off)) as [| |cap]; try discriminate. injection Read as <-.
    change (contents s u d = z) in Enc. subst z. exists (contents s u d),cap.
    split; [exact Lookup|]. split; [reflexivity|]. split; [exact Bits|]. split.
    + unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small,read_at_range.
    + intro l. destruct delta as [y|].
      { unfold contents,at_slot. rewrite <- BP. apply (indexed_address a c lo l rc p y amount u (FromSlot d) Base Index).
        - unfold locate. now rewrite Reg,Slot.
        - exists s. exact (slot_accessible _ _ _ _ _ _ _ _ Bounds (Slots d Home) BP). }
      change (amount = 0) in Index. subst amount. cbn [address_run address_lines rload class_half].
      rewrite Reg. unfold with_slot,raw_address. rewrite Slot,Z.add_0_r.
      exact (reload a c lo l s Bounds rc u d false "rax" "eax" RAX (Slots d Home) BP eq_refl eq_refl).
Qed.

(** A load can overwrite the index register too. We read the offset
    before either destination changes and use the same number for
    the IR addition and the machine address. *)
Lemma read_offset ge x pm st entry u delta c (memory : Memory.mem) :
  pm = allocated_placement (fn x) (lowered x) (context x) -> body pm (context x) entry st u ->
  access_offset_ok x delta = true -> within c entry ->
  (forall sub n, delta = Some (sub,Tmp n) -> In (n,L) (pm_temps pm) -> exists v,
    lookup n (view pm st) = Some v /\ read_temp pm st n L = Some v /\ word_at_class L v = Some v) ->
  free_slots pm (context x) entry u ->
  exists amount, index_at (context x) c u delta amount /\ offset_value ge (view pm st) delta amount.
Proof.
  intros Pm Body Ok Bounds Typed Free. destruct delta as [[sub [n|num|]]|]; try discriminate.
  - cbn [access_offset_ok] in Ok. rewrite !andb_true_iff in Ok. destruct Ok as [[Kind Kept] Reg].
    assert (Member : In (n,L) (pm_temps pm)) by (rewrite Pm; now apply temp_member).
    assert (Physical : SelectPair.physical pm (context x) n = true).
    { rewrite Pm. unfold SelectPair.physical,locate,has_location in *. cbn [allocated_placement pm_home].
      unfold temp_home,key_pm_loc. unfold kept in Kept. rewrite Kept. destruct (nm_find n _) as [r|].
      - destruct r; reflexivity.
      - destruct (slot _ _) as [d|]; [apply Z.eqb_refl|discriminate]. }
    destruct (SelectPair.physical_read pm _ entry st u c memory n L false Bounds Free Body Member Physical)
      as (src & Place & _ & Enc & _).
    destruct (Typed sub n eq_refl Member) as (v & Lookup & Read & _).
    pose proof (integer_read _ _ _ _ _ _ (or_intror eq_refl) Read Enc) as E. subst v.
    exists (displacement_of sub (read_input S64 src u)). split.
    2: { exists (read_input S64 src u). split; [cbn [snd value_x]; now rewrite Lookup|reflexivity]. }
    exists src,(read_input S64 src u). split; [reflexivity|]. split; [exact Place|]. split.
    + intro m. destruct (SelectPair.physical_read pm _ entry st u c m n L false Bounds Free Body Member Physical)
        as (other & Eq & Access & _). rewrite Place in Eq. now injection Eq as <-.
    + symmetry. apply input_range.
  - exists (displacement_of sub num). split; [|exists num; now split].
    exists (Literal num),num. repeat split.
  - exists 0. now split.
Qed.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

Theorem load_run_by (mode : routing a) {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_load.
Proof.
  intros Honest Valid Built Labels Typed x c l pc u Ok Site Cut _ Inv.
  destruct (access_site true load_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (load_shape x e Test) as (p & donor & ptr & delta & side & n & rights & al & d & k & t & Supply & Good & Lines & Source).
  destruct Site as (X & Fn & Listing & Match). unfold matches in Match. rewrite Act in Match.
  assert (Here : pc = start os x /\ instruction_at x ord eb off e (lf_at (lc_frame l))).
  { destruct (lf_at _) as [|name [pred|]|]; try contradiction. destruct Match as [Here|[R _]]; [exact Here|].
    rewrite Empty in R. contradiction. }
  clear Match. destruct Here as [Start Site].
  pose proof Inv as [Ready Outside Origin Path Replay Map Phase Roots Program Locals].
  destruct Phase as [inner fr st cs fuel pc u Frame _ _ _ _|l pc u Control [entry Active] _|l pc u r z Resume _ _|].
  4: { destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _). discriminate. }
  - destruct Site as (b & pre & g & post & _ & _ & _ & _ & _ & Point & _).
    unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks (call_function inner)); [discriminate|].
    injection Frame as <-. cbn [lc_frame placed lf_at fr_at] in Point. destruct (variadic_func _); discriminate.
  - subst pc. destruct l as [[f st locals doom pt] cs m fuel].
    destruct Control as (Doom & Objects & Neg & _).
    cbn [lc_frame lc_callers lf_fn lf_at lf_locals lf_doomed] in Fn,Doom,Objects,Site. subst f doom.
    pose proof (here _ _ _ _ _ _ _ _ Active) as Rep. pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
    pose proof (instruction_position os _ _ _ _ _ _ Act Site) as Pos.
    pose proof (position_lines _ _ _ _ _ Listing _ _ _ Pos) as Placed.
    destruct Site as (b & pre & g & post & B & E & Aligned & Prefix & Pick & Point & _).
    destruct (original_interval true _ _ _ _ _ _ _ _ Aligned Prefix Pick (Original _ B)) as [Chunk All].
    destruct (Source _ Chunk) as (q & old & Src & Size).
    destruct (interval_from true _ _ _ _ _ _ _ _ _ _ _ _ All Src ltac:(destruct k; exact I))
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & Used).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q ptr side n rights al prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      destruct delta; [right; apply in_or_app; right|]; now left. }
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := Let d k (RawLoad t 0) [Tmp q]). set (check := original_guard q ptr side n rights al prior).
    set (ins := prefix_code_from p donor ptr delta gap (check :: locs ++ raw :: (trail ++ extra) ++ rest)).
    assert (Pt : pt = Exec (b_label b) (lead ++ ins) (b_jump b)).
    { rewrite Point. unfold ins,check,raw. destruct delta; cbn [prefix_code_from app];
        repeat (rewrite <- app_assoc; cbn [app]); reflexivity. }
    clear Point. subst pt.
    assert (End : (start os x + List.length (emitted x))%nat =
      (S (List.length (before_block os (index x) (fn x) (lowered x) (context x) ord)) +
       List.length (flat_map (reinst_lines (context x) (eb_label eb)) (flat_map chosen (pre ++ [g]))))%nat).
    { unfold start,emitted. rewrite Act,flat_map_app,Prefix,flat_map_app,length_app.
      cbn [flat_map]. rewrite Pick,app_nil_r. cbn [flat_map]. rewrite app_nil_r. lia. }
    assert (Interior : forall j, (start os x < j < start os x + List.length (emitted x))%nat -> cuts os md j = false).
    { intros j Range. apply (window_interior os md x (start os x) j Built X (Nat.le_refl _)).
      unfold window. rewrite Empty,Nat.sub_diag. exact Range. }
    assert (Eq : emitted x = checked_lines_from (context x) p donor delta side n rights al (rraw_load (context x) t k d)).
    { unfold emitted. rewrite Act. apply Lines. }
    rewrite Eq in Interior,End,Placed.
    unfold load_ok in Good. cbn zeta in Good.
    destruct (SelectLoadLine.scalar_load t k) as [z|] eqn:Width; [|discriminate].
    destruct (base_ok (context x) p delta) eqn:Base; [|discriminate].
    destruct (has_location (context x) d) eqn:Dst; [|discriminate].
    destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
    destruct (access_offset_ok x delta) eqn:Index; [|discriminate].
    rewrite !andb_true_iff, Z.leb_le in Good. destruct Good as [[[[[[[Frame Kind] Span] PI] PH] DI] DH] Fold].
    apply temp_member in PI,DI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
      unfold kept in PH. now rewrite PH,Slot. }
    assert (Ghost : pm_home pm q = HGhost q false).
    { rewrite Pm. cbn [allocated_placement pm_home]. unfold temp_home. destruct (has_home _ _ _) eqn:H; [|reflexivity].
      exfalso. exact (LocatedFrameDemand.proof_absent _ (lowered x) _ _ Unique H (or_introl eq_refl) Q). }
    assert (F : folded pm p ptr delta).
    { destruct delta; [|now apply name_eqb_true in Fold]. apply andb_true_iff in Fold as [D H].
      apply temp_member in D. apply negb_true_iff in H. unfold kept in H. unfold folded. rewrite Inventory.
      split; [exact D|]. split; [intros j J; exact (LocatedCuts.unique_class _ _ _ _ Unique J D)|].
      rewrite Pm. cbn [allocated_placement pm_home pm_lower]. unfold temp_home,lower_home. now rewrite H. }
    set (cur := cursor (fn x) st locals cs (b_label b) ins (b_jump b) m fuel).
    pose proof Path as Initial. destruct Path as (ticks & init & first & Negative & Start & Path).
    assert (Reach : reached md ge c cur).
    { exists ticks,init,first. split; [exact Negative|]. split; [exact Start|]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    rewrite <- Inventory in PI,DI,Q.
    destruct (donor_home x pm p donor ptr delta gap q side n rights al prior (locs ++ raw :: (trail ++ extra) ++ rest)
      (b_label b) (b_jump b) slotP Pm (or_intror Supply) F PI LP Slot)
      as (Use & DUse & Direct & MemberD & slotD & LDnr & SlotD).
    pose proof (Typed _ _ Ready Reach p P Use PI) as Operand.
    destruct (donor_value pm st donor (Typed _ _ Ready Reach donor P DUse MemberD))
      as (donorAddr & cap & Donor & Lower & Bits).
    assert (Body : body pm (context x) entry st u).
    { pose proof Rep as (pl & rc & Plan' & Ctx' & Body).
      cbn [lc_frame lf_fn lf_store] in Plan',Ctx',Body. rewrite Plan in Plan'. injection Plan' as <-.
      rewrite Ctx in Ctx'. injection Ctx' as <-. exact Body. }
    destruct (read_offset ge x pm st entry u delta c m Pm Body Index Bounds
      ltac:(intros sub name IsIndex; subst delta; apply (Typed _ _ Ready Reach name L); destruct sub; first [now left | right; now left]))
      as (amount & AtIndex & Offset).
    { intros name cls ofs Member Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ name cls ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact Member|now left]. }
    destruct (read_base a c lo x pm entry st u p slotP delta amount Pm PH Base PI LP Body Operand AtIndex Bounds)
      as (addr & addrCap & Input & _ & _ & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) c entry m u slotD S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ donor P slotD Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact MemberD|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    pose proof Roots as (K & ro & arrays & Ret & _ & [Old _] & _). pose proof Program as (_ & Plain & Reads & Env).
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (SelectPollPath.follow _ _ _ _ _ _ K m ro u Valid Plain Reads Env Ready Initial Strip Old) as (_ & _ & Current).
    rewrite Inventory in MemberD. destruct (named_operand w md rt K m ro u (lc_frame cur) donor _ slotD Honest Current MemberD DUse Bits LDnr) as [Root Link].
    assert (H : retained_on w md c cur u K ro arrays) by (destruct Ret; constructor; assumption).
    assert (HD : integer_destination pm (context x) c entry m u d).
    { apply (load_destination _ x _ _ _ _ _ _ Ctx Pm DH Dst). intros ofs Place.
      apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ d k ofs Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact DI|now left]. }
    refine (load_segment_by Failure os md x a mode ge (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) w c entry st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p donor addr addrCap donorAddr slotD delta amount cap n rights al (start os x)
      ptr q d t k z K ro arrays side prior Built Labels X Frame Kind Plan Ctx Width HD DI (fun j => U _ _ j DI)
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost Size Span
      (Move _) Fits Offset SlotD Access Input Direct Donor Lower Root Link (conj Count (fun _ => conj Program (conj Ready
        (conj Reach (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip)))))
      H Rep (report_at w md os a c entry _ u K m ro (lc_frame cur) donor _ slotD _ _ _ _
        Ready Active Plan Ctx Body Current MemberD DUse Bits LDnr)
      Placed Interior _).
    intros next v More [_ [last ->]] State Effect (mid & PrefixRun & Mid & Mem & Eff & results & Steps & Preserved & Flow).
    rewrite End, Cut'. apply as_tree, SelectRun.leaf. split; [reflexivity|]. split.
    + now apply Site'.
    + constructor; try assumption.
      * exists ticks,init,first. split; [exact Negative|]. split; [exact Start|eapply SelectLiveness.append_core; eassumption].
      * exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay PrefixRun) Steps).
      * unfold backed. rewrite (proj1 (proj2 (proj2 (proj2 Effect)))). exact Map.
      * apply running; [|exists entry; eapply keep_frame; eassumption|exact Begin]. split; [reflexivity|]. split; [exact Objects|].
        split; [exact Neg|discriminate].
      * eapply private_roots; [exact Ready|exact Active|exact State|exact Roots|exact Effect|reflexivity|discriminate|discriminate|exact (SelectRuntime.linked_origins _ _ Honest)|exact Program|exact Initial|exact Locals| | |].
        { destruct Eff as (_ & _ & _ & _ & Fn' & _). destruct Preserved as (_ & _ & Words).
          rewrite <- Fn' in Words. exact Words. }
        { intros K0 ro0 pl0 rc0 f0 Lower0 Ctx0 Meta BP0 Before.
          destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K0 ro0 u Valid Plain Reads Env Ready Initial PrefixRun Before) as [_ [Live0 _]].
          rewrite BP0 in Live0. rewrite <- Mem. eapply SelectMapFlow.flow_row with (l:=mid) (md:=md) (pl:=pl0); [| |exact Flow|exact Meta|exact Live0];
            rewrite (proj1 (proj2 (SelectLiveness.carry_path _ _ _ _ _ _ _ Valid Plain Reads Env Ready Initial PrefixRun))); [exact Lower0|exact Ctx0]. }
        intros K' ro' Meta Before.
        destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K' ro' u Valid Plain Reads Env Ready Initial PrefixRun Before) as [Reached Live].
        eapply local_demands; [exact Valid|exact Plain|exact Reads|exact Env|exact Ready|exact Reached|exact Steps|exact Flow|
          exact Mid|exact State|exact Meta|exact (proj1 Eff)|exact Live].
      * eapply keep_locals; [exact Active|exact State|exact Locals|discriminate|discriminate|exact Effect|].
        split; [reflexivity|]. split.
        -- symmetry. exact (declarations_from lead p donor ptr delta gap q side n rights al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
        -- destruct Eff as (_ & _ & _ & _ & Fn' & _). destruct Preserved as (_ & _ & Words).
           rewrite <- Fn' in Words. exact Words.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Definition load_run {result : FileCall.exit_contract} := @load_run_by (FileRun a hs) result.

End File.
End CallerMode.
