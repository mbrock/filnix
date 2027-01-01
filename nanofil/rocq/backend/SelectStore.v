(** A checked store either reports the failed [[check]] or writes the
    bytes authorized by the destination pointer. On the second path
    the selector must recover the caller chain and the retained heap
    before execution can continue at the next instruction. *)

From Backend Require SelectPointerDemand.
From Stdlib Require Import List ZArith Bool Relations Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require Import Asm Plan Layout Regs Fuse Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopGuard
  Amd64File Amd64Checks Amd64AllocatedHome Amd64RawStore Located LocatedAllocation LocatedTyped
  SelectRep SelectFile Gimso EmitInst SelectRetained SelectScalar SelectFragment Emit
  Amd64Compiled Amd64StaticUsesLines Amd64Labels Amd64EmitListing SelectLayout SelectDriver
  Amd64AuditCompiler Amd64AuditEffect Amd64Survives SelectMoves SelectLoadForm
  SelectWindows SelectAccessSetup SelectAccessRun SelectAccessPath SelectAccessSource
  SelectLoad SelectReturn SelectStoreForm SelectStoreLine SelectStoreSegment SelectStoreLinks SelectStoreRetained
  SelectLet SelectCompare SelectFootprint SelectInv SelectLiteral.
From Backend Require SelectMap SelectMapActive SelectMapOuter.
From Backend Require SelectSuspended LocatedCuts LocatedFrameDemand SelectLocalKeep SelectLocalHeapWrite.
From Backend Require Import SelectRouting.
Import ListNotations.
Local Open Scope Z_scope.

(** A temporary can share a frame slot with an earlier value. We use
    its current home and the active frame to justify a reload. *)
Section CallerMode.
Context {allow_locals : bool}.

Lemma store_home x pm c s u k d :
  pm = allocated_placement (fn x) (lowered x) (context x) -> within c s ->
  store_value x d k = true ->
  (forall n src off, In (n,src) (pm_temps pm) -> pm_home pm n = HSlot off -> slot_ok (context x) s u off) ->
  store_operand pm (context x) c s u k d.
Proof.
  intros -> Bounds Data Slots. destruct d as [d| |]; [|exact I|discriminate].
  unfold store_value in Data. rewrite !andb_true_iff in Data. destruct Data as [[Member Kept] Place].
  assert (Source : exists src, In (d,src) (function_temps (fn x)) /\ (src = k \/ (src = L /\ k = W))).
  { apply orb_true_iff in Member as [Same|Low].
    - exists k. split; [now apply temp_member|now left].
    - apply andb_true_iff in Low as [Word Long]. exists L. split; [now apply temp_member|].
      right. destruct k; discriminate || now split. }
  split; [exact Source|]. destruct Source as (src & Temp & _). unfold has_location in Place.
  cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc,kept in *. rewrite Kept.
  destruct (nm_find d _) as [r|] eqn:R; [reflexivity|].
  destruct (slot _ _) as [off|] eqn:Slot; [|discriminate]. exists off. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Bounds|]. apply (Slots d src off Temp).
  cbn [allocated_placement pm_home]. unfold temp_home,key_pm_loc. now rewrite Kept,R,Slot.
Qed.

Section File.
Context {OutsideStep : OpenIR.effect}.
Context (w : SelectRuntime.world) (md : Syntax.module) (os : list (list (list line)))
  {rt : linkage} (a : addresses rt (output_lines os)) (ge : genv) (hs : nat -> nat -> havoc).
Let lo := layout_of md.

(** A scalar store changes the payload. A pointer store also writes
    the [[shadow]] array. Both preserve the frame links and the
    [[lower]] words of every suspended caller. *)
Lemma protected_before_result x c entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last mem represented :
  let f := fn x in let pm := lo_place lo f in let rc := context x in
  let cur := cursor f st locals cs b ins j m fuel in
  let next := cursor f last locals cs b rest j mem fuel in
  SelectRuntime.ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  active_frame w md os a c entry (cursor f st locals cs b (lead ++ ins) j m fuel) u -> body pm rc entry st u ->
  chain md (call_machine c) cs entry u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  suspended_demands w md c cur u K ro ->
  SelectMap.mapped_slots w (call_machine c) K m u ->
  SelectMapOuter.covered_shape w (call_machine c) u (stack u) (top_link (call_machine c) u)
    (SelectRuntime.word_at u (top_link (call_machine c) u+8)) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  chain md (call_machine c) cs entry v ls -> body pm rc entry represented v -> mapped v = mapped u ->
  m_regions mem = m_regions m -> keeps_rows K m mem ->
  (forall y, SelectRuntime.protected_word w (call_machine c) K m arrays u y -> bytes v y = bytes u y) ->
  (retained_on w md c next v K ro arrays /\
   SelectRuntime.lock_state w (bytes v) (tls (call_machine c)) = SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) /\
   SelectRuntime.metadata_kept w u v) ->
  body_demands w md next u K ro -> local_roots w md c cur u K ro ->
  (forall x n base, In (x,n) (local_objects f) -> lookup x locals = Some (Some base) ->
    forall i, 0 <= i -> 8*i+8 <= n -> m_aux mem (Values.addr base+8*i) = m_aux m (Values.addr base+8*i)) ->
  active_frame w md os a c entry (cursor f represented locals cs b rest j mem fuel) v /\ resident w md c next v /\
  SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) entry u v.
Proof.
  intros f pm rc cur next Ready Plan Ctx Active Body Chain Callers Parents Scanned Shape Free Saved State Mapping Regions Rows Protected (New & Lock & Meta) [Live Forward] [Excluded Homes] Aux.
  pose proof (bounds_at _ _ _ _ _ _ _ _ Active) as Bounds.
  destruct Active as [Rep Paid Area Slots _ Links Cont Align Limit OriginAt].
  pose proof (Area _ _ Plan Ctx) as Room.
  assert (Pm : pm = allocated_placement f (lowered x) rc).
  { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
  assert (Floor : limit (call_machine c) <= stack entry).
  { pose proof (exit_limit _ _ _ Room). pose proof (exit_nonneg _ _ _ Room).
    unfold at_slot in *. destruct Bounds. lia. }
  split.
  - constructor.
    + exists (lowered x),rc. exact (conj Plan (conj Ctx State)).
    + exact Paid.
    + intros pl r P C. destruct (Area pl r P C) as [A' B' D' E' F' G' Access' I' J'].
      constructor; try assumption. intros y Hy. unfold accessible. rewrite Mapping. now apply Access'.
    + intros pl r name cls off' f' pm' P C InT Occ. destruct (Slots pl r name cls off' P C InT Occ).
      constructor; try assumption. unfold accessible. now rewrite Mapping.
    + exists ls. split; [exact Saved|]. eapply SelectSuspended.keep_callers; [exact Chain|exact Callers|].
      intros y Range. apply Protected. apply SelectRuntime.protect_reserved. unfold reserved,stack_slack. lia.
    + exact (store_links w md c entry u v K m arrays Ready Floor Links Protected).
    + exact Cont.
    + exact Align.
    + rewrite <- Limit. apply read_at_agree. intros i I. cbn in I.
      apply Protected, SelectRuntime.protect_reserved. right.
      destruct (SelectStack.chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & TLS). lia.
    + intros pl r f' P C Framed. destruct (OriginAt _ _ P C Framed) as (which & Kind' & At').
      exists which. split; [exact Kind'|]. refine (eq_trans At' _). f_equal. symmetry. apply read_at_agree.
      intros i I. cbn in I. apply Protected, SelectRuntime.protect_reserved. left.
      pose proof (Area _ _ P C) as Exit. pose proof (proj1 (exit_link _ _ _ Exit Framed)).
      pose proof (exit_limit _ _ _ Exit). destruct Bounds. unfold frame_link,at_slot in *. unfold stack_slack. lia.
  - assert (Words : SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) entry u v).
    { intros d Slot _ _. unfold contents. apply read_at_agree. intros i I. apply Protected,SelectRuntime.protect_reserved.
      left. pose proof (slot_range _ _ _ _ Slot). pose proof (slot_limit _ _ _ _ Slot).
      cbn in I. destruct Bounds. unfold stack_slack,at_slot in *. lia. }
    split; [|exact Words]. exists K,ro,arrays. split; [exact New|]. split.
    { split; [exact Excluded|]. destruct (local_objects f) eqn:E; [apply SelectLocalHomes.absent; exact E|].
      rewrite <- E in Aux.
      refine (SelectLocalHomes.keep_homes w md c cur u K ro next v K ro entry (proj1 (body_frame _ _ _ _ _ Body)) (proj1 (body_frame _ _ _ _ _ State)) Homes eq_refl eq_refl _ Aux _).
      - intros pl r P C _. change (Abi.lower_function (Abi.module_symbols md) f = Some pl) in P.
        rewrite Plan in P. injection P as <-. change (allocated_context (Abi.module_symbols md) f (lowered x) = Some r) in C.
        rewrite Ctx in C. injection C as <-. exact (conj Room Words).
      - intros lw cap Old. eapply home_change; [exact Old|exact Regions|auto|auto|auto|exact Meta]. }
    split.
    + assert (Same : forall name off', In (name,P) (function_temps f) -> pm_lower pm name = HSlot off' ->
        SelectRuntime.word_at v (get_reg S64 RBP v - off') = SelectRuntime.word_at u (get_reg S64 RBP u - off')).
      { intros name off' Class' Slot'. rewrite (proj1 (body_frame _ _ _ _ _ Body)),(proj1 (body_frame _ _ _ _ _ State)).
        assert (SlotOK : slot_ok rc entry u off').
        { apply (Slots _ _ name P off' Plan Ctx); [exact Class'|].
          change (occupies (allocated_placement f (lowered x) rc) name P (HSlot off')).
          rewrite <- Pm. right. split; [reflexivity|exact (eq_sym Slot')]. }
        apply read_at_agree. intros i I. cbn in I. apply Protected, SelectRuntime.protect_reserved. left.
        pose proof (slot_range _ _ _ _ SlotOK). pose proof (slot_limit _ _ _ _ SlotOK).
        destruct Bounds. unfold at_slot in *. unfold stack_slack. lia. }
      split.
      * intros name ptr' Class' Need Not Read' off' Slot'. rewrite (Same _ _ Class' Slot').
        eapply home_change; [exact (Live name ptr' Class' Need Not Read' off' Slot')|reflexivity|auto|auto|auto|exact Meta].
      * split; [|exact (proj2 Forward)]. intros p q ptr Win off Low. cbn zeta.
        unfold SelectRuntime.word_at in Same. rewrite (Same _ _ (proj1 (proj2 Win)) Low). exact (proj1 Forward _ _ _ Win off Low).
    + split.
      2: { split; [|exact (eq_trans Lock Free)].
           eapply SelectMapActive.store_map; [exact Shape|exact Scanned|exact Mapping|exact Meta|exact Regions|].
           intros y [R|R]; apply Protected; [now apply SelectRuntime.protect_reserved|now apply SelectRuntime.protect_frame]. }
      pose proof (waiting_at _ _ _ (cursor f st locals cs b (lead ++ ins) j m fuel) _ _ _ _ _ Chain Rep Callers Parents) as Wait.
      change (suspended_demands w md c (cursor f represented locals cs b rest j mem fuel) v K ro).
      eapply waiting_intro; [exact Saved|exists (lowered x),rc; exact (conj Plan (conj Ctx State))|].
      eapply waiting_change; [exact Chain|exact Wait|exact Regions|exact Rows|exact Meta|].
      intros y Range. apply Protected, SelectRuntime.protect_reserved. left. unfold stack_slack. lia.
Qed.

(** An ordinary store has no result to save. Its frame already
    represents the store that the next instruction will read. *)
Definition protected_after x c entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last mem :=
  protected_before_result x c entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last mem last.

Lemma store_after x c entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last addr z val base obj :
  let f := fn x in let pm := lo_place lo f in let rc := context x in
  let cur := cursor f st locals cs b ins j m fuel in
  let next := cursor f last locals cs b rest j (store_bytes m addr (operand_size z) val) fuel in
  SelectRuntime.ready w md c -> Abi.lower_function (Abi.module_symbols md) f = Some (lowered x) ->
  allocated_context (Abi.module_symbols md) f (lowered x) = Some rc ->
  active_frame w md os a c entry (cursor f st locals cs b (lead ++ ins) j m fuel) u -> body pm rc entry st u ->
  chain md (call_machine c) cs entry u ls -> Forall2 (SelectSuspended.caller md rt u) cs ls ->
  retained_on w md c cur u K ro arrays -> suspended_demands w md c cur u K ro ->
  SelectMap.mapped_slots w (call_machine c) K m u ->
  SelectMapOuter.covered_shape w (call_machine c) u (stack u) (top_link (call_machine c) u)
    (SelectRuntime.word_at u (top_link (call_machine c) u+8)) ->
  SelectRuntime.lock_state w (bytes u) (tls (call_machine c)) = SelectRuntime.released ->
  chain md (call_machine c) cs entry v ls -> body pm rc entry last v -> mapped v = mapped u ->
  (forall y, bytes v y = write_at z (bytes u) addr val y) -> K base -> object_region base (m_regions m) = Some obj ->
  r_life obj = Live -> Values.addr base <= addr -> addr + operand_size z <= r_end obj ->
  body_demands w md next u K ro -> local_roots w md c cur u K ro ->
  active_frame w md os a c entry next v /\ resident w md c next v /\
  SelectLocalKeep.local_words rc (allocated_placement f (lowered x) rc) entry u v.
Proof.
  intros f pm rc cur next Ready Plan Ctx Active Body Chain Callers H Parents Scanned Shape Free Saved State Mapping Store Kept Found Alive Low High Live Excluded.
  refine (protected_after x c entry st locals cs b lead ins rest j m fuel u v K ro arrays ls last (lc_mem next)
    Ready Plan Ctx Active Body Chain Callers Parents Scanned Shape Free Saved State Mapping eq_refl _ _ _ Live Excluded ltac:(intros; reflexivity)).
  - eapply SelectPointerDemand.written_rows; [exact Kept|exact Found|reflexivity|].
    intros p Away. cbn [next cursor lc_mem store_bytes m_bytes m_aux]. destruct (_ && _)%bool eqn:E; [|auto].
    rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt in E. lia.
  - intros y Word. rewrite Store. apply write_bytes_outside.
    pose proof (protected_at _ _ _ _ _ _ _ _ H y Word _ _ Kept Found) as [Away _].
    unfold operand_size in High. lia.
  - exact (retained_write w md c cur next u v K ro arrays _ obj addr z val Ready H
      eq_refl Kept Found Alive Low High Mapping Store).
Qed.

Theorem store_run_by (mode : routing a) {result : FileCall.exit_contract} (Failure : FileCall.accepts_failure result) :
  SelectRuntime.honest w rt -> validated md -> force_pieces (module_code_allocated md) = Some os ->
  unique_labels (output_lines os) = true ->
  (forall c l, SelectRuntime.ready w md c -> reached md ge c l -> located_operands lo l) ->
  preserving_by w md os a ge allow_locals mode (result:=result) fam_store.
Proof.
  intros Honest Valid Built Labels Typed x c l pc u Ok Site Cut _ Inv.
  destruct (access_site true store_item os md x Ok) as (ord & eb & off & e & Act & Test & Empty & Original).
  destruct (store_shape x e Test) as (p & donor & ptr & delta & side & n & al & d & t & Supply & Good & Lines & Source).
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
    destruct (interval_from true _ _ _ _ _ _ _ _ _ _ _ _ All Src I)
      as (prior & lead & gap & locs & trail & Code & Lead & Gap & Skip & Trail & Count & Used).
    destruct (item_facts _ _ X) as (At & _ & Plan & Ctx & _). apply nth_error_In in At.
    pose proof (valid_function_temps _ _ Valid At) as Unique.
    assert (Q : In (q,A) (function_temps (fn x))).
    { apply in_or_app. right. apply in_flat_map. exists b. split; [now apply nth_error_In in B|]. apply in_or_app. right.
      apply in_flat_map. exists (original_guard q ptr side n Write al prior). split; [|now left].
      rewrite (proj1 (proj2 (proj2 Aligned))),flat_map_app. apply in_or_app. left. apply in_or_app. right.
      cbn [flat_map]. rewrite Code. apply in_or_app. left. apply in_or_app. right.
      destruct delta; [right; apply in_or_app; right|]; now left. }
    assert (Next : aligned (lowered x) b eb ((pre ++ [g]) ++ post)) by (now rewrite <- app_assoc).
    destruct (suffix_site os md x X Listing ord b eb (pre ++ [g]) post B E Next)
      as ([Cut' Begin] & extra & rest & Tail & Extra & Site').
    rewrite <- app_assoc in Tail. cbn [app] in Tail. rewrite Code,Tail,<- app_assoc in Point.
    set (raw := RawStore t 0 d (Tmp q)). set (check := original_guard q ptr side n Write al prior).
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
    assert (Eq : emitted x = checked_lines_from (context x) p donor delta side n Write al (rraw_store (context x) t d)).
    { unfold emitted. rewrite Act. apply Lines. }
    rewrite Eq in Interior,End,Placed.
    unfold store_ok in Good. cbn zeta in Good.
    destruct (scalar_store_size t) as [z|] eqn:Width; [|discriminate].
    destruct (Semantics.width_value_class t) as [k|] eqn:Class; [|discriminate].
    destruct (base_ok (context x) p delta) eqn:Base; [|discriminate].
    destruct (slot _ _) as [slotP|] eqn:Slot; [|discriminate].
    destruct (access_offset_ok x delta) eqn:Index; [|discriminate].
    rewrite !andb_true_iff, Z.leb_le in Good. destruct Good as [[[[[[Frame Kind] Span] PI] PH] Data] Fold].
    apply temp_member in PI. apply kind_member in Kind.
    set (pm := lo_place lo (fn x)).
    assert (Pm : pm = allocated_placement (fn x) (lowered x) (context x)).
    { unfold pm,lo,layout_of. cbn [allocated_layout lo_place]. unfold function_placement. now rewrite Plan,Ctx. }
    assert (Inventory : pm_temps pm = function_temps (fn x)) by now rewrite Pm.
    assert (LP : pm_lower pm p = HSlot slotP).
    { rewrite Pm. cbn [allocated_placement pm_lower]. unfold lower_home,key_pm_loc.
      unfold kept in PH. now rewrite PH,Slot. }
    assert (DataOK : store_operand pm (context x) c entry u k d).
    { apply (store_home x pm c entry u k d Pm Bounds Data). intros name src ofs Member Place.
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ name src ofs Plan Ctx); cbn [lc_frame lf_fn];
        rewrite <- Pm; [exact Member|now left]. }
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
    rewrite <- Inventory in PI,Q.
    destruct (donor_home x pm p donor ptr delta gap q side n Write al prior (locs ++ raw :: (trail ++ extra) ++ rest)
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
      as (baseAddr & addrCap & Input & _ & _ & Fits & Move).
    { intros ofs Place. eapply (slots _ _ _ _ _ _ _ _ Active _ _ p P ofs Plan Ctx);
        cbn [lc_frame lf_fn]; rewrite <- Pm; [exact PI|now left]. }
    assert (Access : slot_access (context x) c entry m u slotD S64 Read).
    { apply slot_accessible; [exact Bounds| |exact (proj1 (body_frame _ _ _ _ _ Body))].
      eapply (slots _ _ _ _ _ _ _ _ Active _ _ donor P slotD Plan Ctx); cbn [lc_frame lf_fn]; rewrite <- Pm; [exact MemberD|now right]. }
    assert (U : forall n k j, In (n,k) (pm_temps pm) -> In (n,j) (pm_temps pm) -> j = k).
    { rewrite Inventory. intros name cls j I J. exact (LocatedCuts.unique_class _ _ _ _ Unique J I). }
    assert (Last : prepared_insts (trail ++ extra) = []).
    { unfold prepared_insts in *. now rewrite flat_map_app,Trail,Extra. }
    destruct Roots as (K & ro & arrays & Ret & Excluded & Old & Parents & Scanned & Free). pose proof Program as (_ & Plain & Reads & Env).
    pose proof (SelectMapActive.active_shape _ _ _ _ a c entry (cursor (fn x) st locals cs (b_label b) (lead ++ ins) (b_jump b) m fuel) u K ro arrays Valid Ready (SelectRuntime.linked_origins _ _ Honest)
      Map At Active Ret (proj1 Scanned)) as Shape.
    pose proof (local_locations ge lo [] (fn x) st locals cs (b_label b) lead ins (b_jump b) m fuel Lead) as Strip.
    destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Initial Strip Old) as [_ Current].
    rewrite Inventory in MemberD. destruct (named_operand w md rt K m ro u (lc_frame cur) donor _ slotD Honest (proj1 Current) MemberD DUse Bits LDnr) as [Root Link].
    assert (H : retained_on w md c cur u K ro arrays) by (destruct Ret; constructor; assumption).
    destruct (suspended_at _ _ _ _ _ _ _ _ Active) as [ls [Chain Callers]].
    pose proof (area _ _ _ _ _ _ _ _ Active _ _ Plan Ctx) as Room.
    refine (store_segment_by Failure os md x a mode ge (region_post m (rep os md (inv_by w md os a ge allow_locals mode))) w c st locals cs (b_label b)
      lead gap locs (trail ++ extra) rest (b_jump b) m fuel u p donor baseAddr addrCap donorAddr slotD delta amount cap n al (start os x)
      ptr q d t k z entry ls K ro arrays side prior Built Labels X Frame Kind Width Class DataOK
      Lead Gap Skip Last F Q (fun j => U _ _ j Q) Ghost Size Span (Move _) Fits Offset SlotD Access Input Direct Donor Lower
      Root Link
      (report_at w md os a c entry _ u K m ro (lc_frame cur) donor _ slotD _ _ _ _
        Ready Active Plan Ctx Body (proj1 Current) MemberD DUse Bits LDnr) (conj Count (fun _ => conj Program (conj Ready
        (conj Reach (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip)))))
      H Chain Body Room _ Placed Interior _).
    { intros next More. apply (Typed _ _ Ready). exists ticks,init,first. split; [exact Negative|].
      split; [exact Start|]. eapply SelectLiveness.append_core; [|exact More]. eapply SelectLiveness.append_core; [exact Path|now apply skip_locations]. }
    intros last v addr val id obj next More Saved State Mapping Store EqId Kept Found Alive Low High.
    rewrite EqId in Low.
    destruct (SelectForwardKeep.follow_body _ _ _ _ _ _ K ro u Valid Plain Reads Env Ready Reach More Current) as [Later Live].
    destruct (store_after x c entry st locals cs (b_label b) lead ins rest (b_jump b) m fuel u v K ro arrays ls last
      addr z val id obj Ready Plan Ctx Active Body Chain Callers H Parents Scanned Shape Free Saved State Mapping Store Kept Found
      Alive Low High Live Excluded) as (After & Resident & Words).
    rewrite End, Cut'. apply local_leaf. split; [reflexivity|]. split.
    + now apply Site'.
    + constructor; try assumption.
      * exact (replay_local _ _ _ _ _ _ _ Program Ready (replay_local _ _ _ _ _ _ _ Program Ready Replay Strip) More).
      * unfold backed. rewrite Mapping. exact Map.
      * apply running; [|now exists entry|exact Begin]. split; [reflexivity|]. split; [exact Objects|]. split; [exact Neg|discriminate].
      * eapply SelectLocalHeapWrite.heap_write; [exact Locals|exact (proj1 (body_frame _ _ _ _ _ Body))|exact (proj1 (body_frame _ _ _ _ _ State))|exact Plan|exact Ctx|exact Room|exact Words| |exact (proj1 Excluded)|exact Kept|exact Found|reflexivity|].
        -- exact (declarations_from lead p donor ptr delta gap q side n Write al prior locs raw (trail ++ extra) rest Lead Gap Skip Last I).
        -- intros y Away. split; [|reflexivity]. unfold store_bytes. cbn [m_bytes].
           destruct ((addr <=? y) && (y <? addr + operand_size z)) eqn:Inside; [|reflexivity].
           rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Inside. lia.
  - subst pc. destruct Resume as (y & Y & R & Bound). pose proof (resume_bound os md _ _ R).
    destruct (file_apart os md x y Built X Y) as [->|[A|A]]; unfold finish in *; lia.
Qed.

Definition store_run {result : FileCall.exit_contract} := @store_run_by (FileRun a hs) result.
End File.
End CallerMode.
