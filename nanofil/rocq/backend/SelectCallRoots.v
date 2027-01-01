(** A call must leave the collector a path to every pointer the
    caller will read after the return. The result does not exist
    yet, so the collector need not follow the old value in its slot. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Backend Require SelectLocalStart SelectLocalState SelectRest.
From Backend Require Import Asm Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64StaticUsesLines
  Located LocatedAllocation LocatedNeed LocatedLive Gimso SelectRep SelectStack SelectEntry SelectCall
  SelectRuntime SelectDriver SelectRetained SelectLiveness.
From Backend Require SelectSuspended SelectMapActive SelectMapMove SelectInv.
Import ListNotations.
Local Open Scope Z_scope.

Lemma empty_done lf : local_objects (lf_fn lf) = [] -> lf_locals lf = [] ->
  SelectSuspended.call_suffix lf -> SelectLocalState.done_at lf.
Proof.
  intros Objects Empty (block & lead & op & tail & Member & Body & _ & Point). split; [auto|].
  rewrite Point. cbn [SelectLocalState.remaining].
  destruct (SelectLocalPrefix.declarations tail) as [|[x n] more] eqn:E; [reflexivity|].
  exfalso. assert (Bad : In (x,n) (local_objects (lf_fn lf))).
  { unfold local_objects. apply in_flat_map. exists block. split; [exact Member|].
    rewrite Body,flat_map_app. apply in_or_app. right. cbn [flat_map]. apply in_or_app. right.
    change (In (x,n) (SelectLocalPrefix.declarations tail)). rewrite E. now left. }
  now rewrite Objects in Bad.
Qed.

Lemma suspend_cells w md base c f st locals b ins rest j cs m fuel pl rc s u ls entry K ro pd :
  let sy := Abi.module_symbols md in
  let l := mkLConfig (mkLFrame f st locals None (Exec b ins j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in
  empty_ok lf -> rc_framed rc = true ->
  SelectLocalState.live w md c l u -> SelectLocalPrefix.declarations ins = SelectLocalPrefix.declarations rest ->
  local_roots w md c l u K ro ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc s st u -> chain md (call_machine base) cs s u ls ->
  metadata_kept w u entry -> (forall p, stack u <= p < stack (call_machine base)+8 -> bytes entry p = bytes u p) ->
  waiting w md K m ro entry (lf,pd) (frame_link rc s) ->
  resting w md K m ro entry (SelectLocalState.local_cursor (fst (local_space w)) cs) (lf,pd) (frame_link rc s).
Proof.
  intros sy l lf Empty Framed Alive Later [Excluded Homes] Plan Ctx Body Chain Meta Same Temps. split; [exact Temps|].
  assert (End : local_objects f <> [] -> SelectLocalState.used_to w l =
      used_end (SelectLocalState.local_cursor (fst (local_space w)) cs) lf).
  { intro Has. unfold SelectLocalState.used_to,used_end,SelectLocalState.cost,l,lf.
    cbn [lc_frame lf_fn lf_at lc_callers SelectLocalState.remaining].
    rewrite Later. destruct (local_objects f); [contradiction|reflexivity]. }
  split.
  { split; [exact Empty|]. intro Has. cbn [fst]. rewrite <- (End Has).
    destruct (Alive Has) as (_ & _ & _ & _ & _ & Span & _). exact (proj1 Span). }
  intro Has.
  assert (Base : SelectRest.linked_bp md f u (frame_link rc s)).
  { intros p r P R. fold sy in P,R. rewrite Plan in P. injection P as <-. rewrite Ctx in R. injection R as <-.
    split; [exact Framed|rewrite (proj1 (body_frame _ _ _ _ _ Body)); unfold frame_link,at_slot; lia]. }
  destruct (Alive Has) as (_ & _ & Once & Unique & Low & Span & High & _ & Layout).
  split; [exact Once|]. split; [exact Unique|]. split; [exact Excluded|]. split; [exact Low|]. split; [exact High|].
  intros p r P R bp x n Member. change (Abi.lower_function sy f = Some p) in P. rewrite Plan in P. injection P as <-.
  change (allocated_context sy f pl = Some r) in R. rewrite Ctx in R. injection R as <-.
  destruct (Layout pl rc Plan Ctx x n Member) as [Test Known]. split; [exact Test|].
  assert (Preserve : forall a, frame_link rc s + cx_base (rc_cx rc) - depth rc <= a < frame_link rc s + cx_base (rc_cx rc) -> bytes entry a = bytes u a).
  { intros a' A. apply Same. pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold at_slot,frame_link in *. unfold at_slot in *. lia. }
  rewrite (End Has),(proj2 (Base pl rc Plan Ctx)) in Known.
  cbn [l lc_frame lf lf_at fst SelectLocalState.remaining] in Known |- *. rewrite Later in Known.
  destruct (existsb _ _).
  { split; [exact (proj1 Known)|]. exact (saved_zero _ _ _ _ _ _ _ _ Test Preserve (proj2 Known)). }
  destruct Known as (id & At & Installed).
  destruct (SelectLocalInit.storage rc x) as [[obj root]|] eqn:Store;
    [|unfold SelectLocalInit.layout_ok in Test; now rewrite Store in Test].
  exists id,obj,root. split; [exact At|].
  assert (Aux := Homes pl rc Plan Ctx Framed x n id obj root Member At Test Store).
  rewrite (proj2 (Base pl rc Plan Ctx)) in Aux.
  destruct (saved_cell w K m ro u K m ro entry _ _ _ _ _ _ _ _ _ _ Test Store (Excluded x n id Member At)
    (same_rows _ _) ltac:(intros; eapply home_change; eauto) Preserve Installed Aux) as [NewCell Roots]. auto.
Qed.

Theorem push_live w md ge c f st locals b lead rest j cs m fuel res conv call g first bs init pl rc s u ls snapshot entry :
  let outer := call_machine c in let sy := Abi.module_symbols md in
  let l := mkLConfig (mkLFrame f st locals None (Exec b (lead ++ call :: rest) j)) cs m fuel in
  let lf := mkLFrame f st locals None (Exec b rest j) in
  let callers := (lf,mkPending res conv)::cs in
  empty_ok lf -> rc_framed rc = true ->
  SelectLocalState.live w md c l u -> SelectLocalPrefix.declarations (call::rest) = SelectLocalPrefix.declarations rest ->
  map fst (Validate.inst_temp_defs call) = Single.result_names res ->
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> reached md ge c l -> resident w md c l u -> Fuse.prepared_insts lead = [] ->
  fn_blocks g = first::bs -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  body (function_placement sy f) rc s st u -> chain md outer cs s u ls ->
  (exists rt, Forall2 (SelectSuspended.caller md rt u) cs ls) ->
  suspended md outer cs s u ls rc snapshot entry -> bytes snapshot = bytes entry ->
  chain md outer callers entry entry (frame_link rc s::ls) ->
  mapped entry = mapped u -> private_change outer u entry ->
  (forall p, stack s <= p -> ~ cc outer p -> bytes entry p = bytes u p) ->
  (exists os rt (a : Amd64File.addresses rt (Amd64AuditCompiler.output_lines os)),
    origin_links w rt /\ backed c u /\ In (IFunc f) md /\ SelectInv.active_frame w md os a c s l u) ->
  (forall K ro, active_demands w md c l u K ro -> metadata_kept w u entry ->
    incoming_roots w md K m ro entry (lc_frame (entry_state g init first callers m fuel))) ->
  resident w md c (entry_state g init first callers m fuel) entry.
Proof.
  intros outer sy l lf callers Empty Framed Local Later Defs V Plain Reads Env Ready Path (K & ro & arrays & Heap & [Excluded Homes] & [Active _] & Older & [Pages Words] & Free)
    Skip Blocks Plan Ctx Body Chain [rt Count] (_ & Intact & Order & Same & Bounds & _ & Top & _) Bytes Child Map Change Above
    (os & link & a & Origins & Backed & Fn & Frame) Incoming.
  unfold top_link in Top. rewrite Bytes in Same,Top.
  pose proof (suspended_floor _ _ _ (body_frame _ _ _ _ _ Body) Bounds) as Floor.
  assert (Meta : metadata_kept w u entry).
  { intros x M. apply Change. destruct (proj2 (proj2 (initial_origins _ _ _ Ready)) x M) as [_ Away].
    unfold reserved,cc,cc_at,outer in *. lia. }
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Heap Map Change) as New.
  exists K,ro,arrays. split; [destruct New; constructor; assumption|].
  split.
  { split; [intros x n base Member Eq|intros pl' rc' P' C' F' x n base obj root Member Eq];
      change (lookup x (SelectLocalStart.pending g) = Some (Some base)) in Eq;
      rewrite (SelectLocalStart.undeclared g x n Member) in Eq; discriminate. }
  split; [apply at_cut; [eapply SelectForwardWindow.arrival; exact Blocks|exact (Incoming K ro Active Meta)]|]. split.
  2: { split; [|exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free)].
       refine (SelectMapActive.push_map w md os link a c s l u K ro arrays entry V Ready Origins Backed Fn Frame Heap
         (conj Pages Words) Map Meta Top _).
       intros p P Away. destruct (Z_le_dec (stack s) p); [now apply Above|].
       pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)). apply Same. lia. }
  exists (frame_link rc s::ls). split.
  2: { pose proof (chain_links _ _ _ _ _ _ Child) as Prefix. unfold top_link in *.
       now rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Child))) in Prefix. }
  constructor.
  2: { assert (State : SelectRep.active md s l u) by (exists pl,rc; auto).
       pose proof (waiting_at w md c l u K ro s ls Chain State Count Older) as Prev.
       eapply waiting_change; [exact Chain|exact Prev|reflexivity|apply same_rows|exact Meta|intros; apply Same; lia]. }
  refine (suspend_cells w md c c f st locals b (lead ++ call::rest) rest j cs m fuel pl rc s u ls entry K ro (mkPending res conv)
    Empty Framed Local (eq_trans (SelectFragment.skip_declarations _ _ Skip) Later)
    (conj Excluded Homes) Plan Ctx Body Chain Meta Same _).
  intros plan ctx Lower Alloc n p Class Need SkipResult Read off Low.
  change (Abi.lower_function sy f = Some plan) in Lower. rewrite Plan in Lower. injection Lower as <-.
  change (allocated_context sy f pl = Some ctx) in Alloc. rewrite Ctx in Alloc. injection Alloc as <-.
  pose proof (local_locations ge (layout_of md) [] f st locals cs b lead (call::rest) j m fuel Skip) as Locs.
  destruct (carry_path _ _ _ _ _ _ _ V Plain Reads Env Ready Path Locs) as (At & _ & Back).
  destruct (reached_ready _ _ _ _ _ V Plain Reads Env Ready At) as [_ [D Before]].
  assert (Live : needed f (Exec b (call::rest) j) n).
  { eapply carry; [exact Before|apply instr|exact Need|]. rewrite Defs. exact SkipResult. }
  pose proof (Active n p Class (proj1 (Back n Live Class ltac:(auto) off Low)) ltac:(auto) Read off Low) as Root.
  change (pm_lower (function_placement sy f) n = HSlot off) in Low.
  unfold function_placement in Low. rewrite Plan,Ctx in Low.
  destruct (home_slot _ _ _ n P off (or_intror (conj eq_refl (eq_sym Low)))) as [key Slot].
  replace (frame_link rc s + cx_base (rc_cx rc)) with (get_reg S64 RBP u) by
    (rewrite (proj1 (body_frame _ _ _ _ _ Body)); unfold frame_link,at_slot; lia).
  unfold word_at. rewrite (read_at_agree S64 (bytes entry) (bytes u)).
  - eapply home_change; [exact Root|reflexivity|auto|auto|auto|exact Meta].
  - rewrite (proj1 (body_frame _ _ _ _ _ Body)). apply Intact. left. now exists key,off.
Qed.
