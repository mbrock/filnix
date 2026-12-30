(** A pointer store can call the runtime twice before it writes the
    pointer. The processor can lose scratch registers at either call.
    The collector still needs the pointers that the IR read at the
    check, so we keep their original stack slots throughout the store. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectReturn SelectRuntime SelectRetained SelectRuntimePoll
  SelectPoll SelectCopy SelectFragment SelectMoves SelectFlow Amd64AllocatedHome SelectMap SelectMapKeep SelectMapLocal.
Import ListNotations.
Local Open Scope Z_scope.

Definition physical l t := mkLConfig (with_store (lc_frame l) (after_poll (lf_store (lc_frame l)) t))
  (lc_callers l) (lc_mem l) (lc_fuel l).

Definition same_slots pm s u t := forall n k d, In (n,k) (pm_temps pm) -> occupies pm n k (HSlot d) ->
  contents s t d = contents s u d.

Lemma slot_demands w md K m ro s u t fr :
  same_slots (function_placement (Abi.module_symbols md) (lf_fn fr)) s u t -> metadata_kept w u t ->
  demands w md K m ro u fr (stack s - 8) [] -> demands w md K m ro t fr (stack s - 8) [].
Proof.
  intros Slots Meta Old n p Class Need Skip Read d Slot.
  assert (Member : In (n,P) (pm_temps (lo_place (layout_of md) (lf_fn fr)))).
  { unfold layout_of. now rewrite allocated_inventory. }
  change (home_lower w K m ro t (contents s t d) (ptr_cap p)).
  rewrite (Slots n P d Member (or_intror (conj eq_refl (eq_sym Slot)))).
  eapply home_change; [exact (Old _ _ Class Need Skip Read d Slot)|reflexivity|auto|auto|exact Meta].
Qed.

Section Store.
Context {rt os} (a : addresses rt (output_lines os)) (w : SelectRuntime.world) (md : Syntax.module)
  (c : function_call) (s : machine) (l : lconfig) (base : oid) (ro : oid -> bool).
Let pm := function_placement (Abi.module_symbols md) (lf_fn (lc_frame l)).

Record pending_store (K : oid -> Prop) arrays t : Prop := {
  running : active_frame w md os a c s (physical l t) t;
  mapped_stack : backed c t;
  retained : retained_on w md c l t K ro arrays;
  current_roots : demands w md K (lc_mem l) ro t (lc_frame l) (stack s - 8) [];
  older_roots : suspended_demands w md c l t K ro;
  scanned : mapped_slots w (call_machine c) K (lc_mem l) t;
  unlocked : lock_state w (bytes t) (tls (call_machine c)) = released;
  destination : forall K', demands w md K' (lc_mem l) ro t (lc_frame l) (stack s - 8) [] -> K' base;
  private_bases : local_roots w md c l t K ro /\ SelectLocalState.live w md c l t /\
    forall b, lf_at (lc_frame l) <> Enter b None
}.

Lemma keep_private K u t : active_frame w md os a c s (physical l u) u ->
  local_roots w md c l u K ro -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> metadata_kept w u t ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u t) ->
  local_roots w md c l t K ro /\ SelectLocalState.live w md c l t /\ forall b, lf_at (lc_frame l) <> Enter b None.
Proof.
  intros State [Away Homes] Alive Point Meta Words. split; [split; [exact Away|]|split; [|exact Point]].
  - destruct (local_objects (lf_fn (lc_frame l))) eqn:E; [now apply SelectLocalHomes.absent|].
    pose proof (continuation _ _ _ _ _ _ _ _ State) as Top. cbn [physical lc_callers] in Top.
    rewrite (proj1 (Alive ltac:(rewrite E; discriminate))) in Top. change (s = call_machine c) in Top.
    refine (SelectLocalHomes.keep_homes w md c l u K ro l t K ro Homes eq_refl eq_refl _ _ _).
    + intros pl rc P C _. rewrite <- Top. exact (conj (area _ _ _ _ _ _ _ _ State _ _ P C) (Words _ _ P C)).
    + reflexivity.
    + intros lw cap Old. eapply home_change; [exact Old|reflexivity|auto|auto|exact Meta].
  - intros Any. pose proof (continuation _ _ _ _ _ _ _ _ State) as Top. cbn [physical lc_callers] in Top.
    rewrite (proj1 (Alive Any)) in Top. change (s = call_machine c) in Top. revert Any.
    eapply SelectLocalState.carry; [exact Alive|reflexivity|reflexivity|reflexivity|exact Point|exact Point|reflexivity|auto|].
    intros pl rc f P C x n Test. rewrite <- Top.
    eapply SelectLocalKeep.kept_binding; [exact Test|exact (area _ _ _ _ _ _ _ _ State _ _ P C)|exact (Words _ _ P C)].
Qed.

Lemma local_store K arrays u t : SelectRuntime.ready w md c -> pending_store K arrays u ->
  SelectRep.active md s (physical l t) t -> mapped t = mapped u -> local_bytes s u t -> same_slots pm s u t ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u t) ->
  (active_frame w md os a c s (physical l t) t -> metadata_kept w u t -> mapped_slots w (call_machine c) K (lc_mem l) t) ->
  pending_store K arrays t.
Proof.
  intros Ready [State Back Heap Live Wait Scanned Free Dest [Apart [Alive Point]]] Active Map Bytes Slots Words Scan.
  pose proof (outer_change c s u t (bounds_at _ _ _ _ _ _ _ _ State) Map Bytes) as Change.
  assert (Meta : metadata_kept w u t).
  { exact (SelectRetained.private_metadata _ _ _ _ _ Ready Change). }
  assert (After : active_frame w md os a c s (physical l t) t).
  { eapply keep_frame_local; [exact Ready|exact State|exact Active|reflexivity|exact Map|reflexivity|exact Bytes]. }
  constructor; [exact After| | | | |exact (Scan After Meta)| | |].
  - intros x L. rewrite Map. now apply Back.
  - eapply retained_change; eassumption.
  - eapply slot_demands; eassumption.
  - destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
    change (suspended_demands w md c (physical l t) t K ro).
    eapply local_callers; [exact Chain|exact Parents| |exact (here _ _ _ _ _ _ _ _ State)|exact Active|
      reflexivity|reflexivity|exact Bytes|exact Meta|exact Wait].
    eapply higher_chain; [exact Chain|]. intros. apply Bytes. lia.
  - exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free).
  - intros K' New. apply Dest. eapply slot_demands; [| |exact New].
    + intros n k d InT Occ. symmetry. now apply (Slots n k d).
    + intros x M. destruct (Meta x M). now split.
  - exact (keep_private _ _ _ State Apart Alive Point Meta Words).
Qed.

(** We use the same register description on both paths. If the
    processor skips the call, it still has the old register values. *)
Lemma normalize u st : SelectRuntime.ready w md c ->
  active_frame w md os a c s (mkLConfig (with_store (lc_frame l) st) (lc_callers l) (lc_mem l) (lc_fuel l)) u ->
  (forall h, h <> HReg HR10 -> h <> HReg HR11 -> st h = lf_store (lc_frame l) h) ->
  active_frame w md os a c s (physical l u) u.
Proof.
  intros Ready State Eq. eapply keep_frame_local; [exact Ready|exact State| |reflexivity|reflexivity|reflexivity|unfold local_bytes; intros; reflexivity].
  destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P & C & Homes & Frame).
  exists pl,rc. split; [exact P|]. split; [exact C|]. constructor; [|exact Frame].
  intros n k h M O. specialize (Homes _ _ _ M O).
  cbn [lc_frame with_store lf_store] in Homes. cbn [physical lc_frame with_store lf_store].
  destruct h as [r|d|]; [|unfold after_poll; rewrite <- Eq by discriminate; exact Homes|exact I].
  destruct Homes as [Kind Cell]. split; [exact Kind|]. destruct r; try reflexivity;
    cbn [after_poll]; rewrite <- Eq by discriminate; exact Cell.
Qed.

Lemma scratch_store K arrays u t : SelectRuntime.ready w md c -> pending_store K arrays u ->
  bytes t = bytes u -> mapped t = mapped u ->
  (forall r, r <> RAX -> r <> RDX -> r <> RSI -> r <> RDI -> r <> RCX -> r <> R8 -> r <> R9 -> regs t r = regs u r) ->
  pending_store K arrays t.
Proof.
  intros Ready State Bytes Map Regs.
  eapply local_store; [exact Ready|exact State| |exact Map|unfold local_bytes; intros; now rewrite Bytes|unfold same_slots,contents; intros; now rewrite Bytes|
    unfold SelectLocalKeep.local_words,contents; intros; now rewrite Bytes|].
  2: { intros. exact (same_words _ _ _ _ _ _ Bytes Map (scanned _ _ _ State)). }
  destruct (here _ _ _ _ _ _ _ _ (running _ _ _ State)) as (pl & rc & P & C & Homes & BP & SP & TP & Saved & Words).
  assert (Same : forall r, get_reg S64 (home_register r) t = get_reg S64 (home_register r) u).
  { intro r. unfold get_reg. rewrite Regs by (destruct r; discriminate). reflexivity. }
  exists pl,rc. split; [exact P|]. split; [exact C|]. constructor.
  - intros n k h M O. specialize (Homes _ _ _ M O). destruct h as [r|d|]; [|unfold contents; rewrite Bytes; exact Homes|exact I].
    rewrite Same. destruct Homes as [Kind Cell]. split; [exact Kind|]. destruct r; try exact Cell;
      cbn [physical lc_frame with_store lf_store after_poll]; unfold get_reg; rewrite Regs by discriminate; reflexivity.
  - split; [unfold get_reg; rewrite Regs by discriminate; exact BP|].
    split; [unfold stack,get_reg; rewrite Regs by discriminate; exact SP|]. split; [exact TP|].
    split; [intros r InR Miss; rewrite Same; now apply Saved|rewrite Bytes; exact Words].
Qed.

(** The auxiliary address has its own stack slot. Writing it must
    preserve every occupied slot, including the destination's lower. *)
Lemma save_aux K arrays u pl rc d x :
  let sy := Abi.module_symbols md in let f := lf_fn (lc_frame l) in
  let t := set_bytes (write_at S64 (bytes u) (at_slot s d) x) u in
  SelectRuntime.ready w md c -> pending_store K arrays u ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc -> slot_ok rc s u d ->
  (forall n k, In (n,k) (pm_temps pm) -> ~ occupies pm n k (HSlot d)) ->
  validated md -> In (IFunc f) md -> origin_links w rt -> slot (rc_cx rc) KAux = Some d ->
  SelectAuxPrivate.headers f pl rc s u ->
  pending_store K arrays t /\ same_slots pm s u t /\ contents s t d = wrap S64 x.
Proof.
  intros sy f t Ready State Plan Ctx Slot Apart Valid Fn Origins Aux Heads.
  destruct (here _ _ _ _ _ _ _ _ (running _ _ _ State)) as (pl' & rc' & P & C & Homes & Frame).
  change (Abi.lower_function sy f = Some pl') in P. change (allocated_context sy f pl' = Some rc') in C.
  rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  assert (Slots : same_slots pm s u t).
  { intros n k e M O. apply spill_other; [intro E; subst e; exact (Apart n k M O)| |exact (slot_align _ _ _ _ Slot)].
    exact (proj1 (proj2 (proj2 (Homes n k _ M O)))). }
  split; [|split; [exact Slots|apply read_write_at_same]].
  pose proof (private_slot _ _ _ _ x Slot Frame) as Local.
  eapply local_store; [exact Ready|exact State| |reflexivity|exact Local|exact Slots| |].
  2: { intros p r g L R. fold sy f in L,R. unfold g in L,R. fold f in L,R.
       rewrite Plan in L. injection L as <-. rewrite Ctx in R. injection R as <-.
       intros e Good _ Ne. unfold t. rewrite spill_other; [reflexivity|congruence|exact (slot_align _ _ _ _ Good)|exact (slot_align _ _ _ _ Slot)]. }
  2: { intros After Meta.
       refine (local_map w md os a c s (physical l t) u t u pl rc K Ready Origins Valid Fn Plan Ctx After Frame eq_refl
         Local eq_refl (metadata_at _ _ _ _ _ _ _ _ (retained _ _ _ State)) Meta _ _ (scanned _ _ _ State)).
       { eapply SelectAuxPrivate.private_arrays; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Meta|reflexivity|exact Heads|
           exact (area _ _ _ _ _ _ _ _ (running _ _ _ State) _ _ Plan Ctx)|].
         intros e Good _ Ne. unfold t. rewrite spill_other; [reflexivity|congruence|exact (slot_align _ _ _ _ Good)|exact (slot_align _ _ _ _ Slot)]. }
       intros e _ Al Away Old. eapply classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |].
       - intros y obj Keep At. split; [exact Keep|now exists obj].
       - unfold t. rewrite spill_other; [exact Old| |exact Al|exact (slot_align _ _ _ _ Slot)].
         intro Eq. subst e. exact (Away KAux (or_introl eq_refl) Aux). }
  exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. constructor.
  - intros n k h M O. specialize (Homes _ _ _ M O). destruct h as [r|e|]; try exact Homes.
    rewrite (Slots n k e M O). exact Homes.
  - apply frame_store; [exact Frame|exact (slot_clear _ _ _ _ Slot)].
Qed.
End Store.
