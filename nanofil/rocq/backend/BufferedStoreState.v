(** A pointer store can call the runtime before it writes either word.
    The private [[frame]] preserves the lower slots and the adapter’s
    return address. The public call still owns the destination. *)
From Backend Require BufferedAccess BufferedBase BufferedFrame FixedSender.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64File Amd64AuditCompiler Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso SelectTerms SelectRep
  SelectStack SelectInv SelectDriver SelectReturn SelectRuntime SelectRetained SelectRuntimePoll
  SelectPoll SelectCopy SelectFragment SelectMoves SelectFlow Amd64AllocatedHome SelectMap SelectMapKeep SelectMapLocal.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require Import SelectStoreState.
From Backend Require RootSaved ProviderRoot PacketRoot ColdOrigin.
Section Store.
Context {rt os} (a : addresses rt (output_lines os)) (w : SelectRuntime.world) (md : Syntax.module)
  (c inner : function_call) (s : machine) (l : lconfig) (base : oid) (ro : oid -> bool).
Let pm := function_placement (Abi.module_symbols md) (lf_fn (lc_frame l)).

Record pending_store (K : SelectFootprint.tracked) arrays t : Prop := {
  running : active_frame w md os a inner s (physical l t) t;
  intact : BufferedFrame.intact c inner t;
  mapped_stack : FixedSender.backed c t;
  retained : retained_on w md c l t K ro arrays;
  current_roots : demands w md K (lc_mem l) ro t (lc_frame l) (stack s - 8) [];
  older_roots : suspended_demands w md c l t K ro;
  scanned : mapped_slots w (call_machine c) K (lc_mem l) t;
  unlocked : lock_state w (bytes t) (tls (call_machine c)) = released;
  destination : forall (K' : tracked), demands w md K' (lc_mem l) ro t (lc_frame l) (stack s - 8) [] -> K' base;
  private_bases : local_roots w md c l t K ro /\ SelectLocalState.live w md c l t /\
    forall b, lf_at (lc_frame l) <> Enter b None
}.

Lemma keep_private K u t : active_frame w md os a inner s (physical l u) u ->
  SelectRep.active md s (physical l t) t ->
  local_roots w md c l u K ro -> SelectLocalState.live w md c l u ->
  (forall b, lf_at (lc_frame l) <> Enter b None) -> metadata_kept w u t ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u t) ->
  local_roots w md c l t K ro /\ SelectLocalState.live w md c l t /\ forall b, lf_at (lc_frame l) <> Enter b None.
Proof.
  intros State Active [Away Homes] Alive Point Meta Words.
  pose proof (SelectLocalState.active_base _ _ _ _ (here _ _ _ _ _ _ _ _ State)) as Before.
  pose proof (SelectLocalState.active_base _ _ _ _ Active) as After.
  split; [split; [exact Away|]|split; [|exact Point]].
  - refine (SelectLocalHomes.keep_homes w md c l u K ro l t K ro s Before After Homes eq_refl eq_refl _ _ _).
    + intros pl rc P C _. exact (conj (area _ _ _ _ _ _ _ _ State _ _ P C) (Words _ _ P C)).
    + reflexivity.
    + intros lw cap Old. eapply home_change; [exact Old|reflexivity|auto|auto|auto|exact Meta].
  - eapply SelectLocalState.carry; [exact Alive|reflexivity|reflexivity|reflexivity|exact Point|exact Point|reflexivity|auto|exact Before|exact After|].
    intros pl rc f P C x n Test.
    eapply SelectLocalKeep.kept_binding; [exact Test|exact (area _ _ _ _ _ _ _ _ State _ _ P C)|exact (Words _ _ P C)].
Qed.

Lemma local_store K arrays u t : BufferedAccess.setup w md c inner -> pending_store K arrays u ->
  SelectRep.active md s (physical l t) t -> mapped t = mapped u -> local_bytes s u t -> same_slots pm s u t ->
  (forall pl rc, let f := lf_fn (lc_frame l) in Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc -> SelectLocalKeep.local_words rc (allocated_placement f pl rc) s u t) ->
  (active_frame w md os a inner s (physical l t) t -> metadata_kept w u t -> mapped_slots w (call_machine c) K (lc_mem l) t) ->
  pending_store K arrays t.
Proof.
  intros Ready [State Saved Back Heap Live Wait Scanned Free Dest [Apart [Alive Point]]] Active Map Bytes Slots Words Scan.
  pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
  pose proof (BufferedAccess.preserve _ _ _ G) as Preserve.
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & TLS & Limit & Top & _).
  destruct (bounds_at _ _ _ _ _ _ _ _ State) as [High Lim].
  pose proof (outer_change c s u t ltac:(split;lia) Map Bytes) as Change.
  assert (Meta : metadata_kept w u t).
  { exact (SelectRetained.private_metadata_by _ _ _ _ _ Preserve Change). }
  assert (After : active_frame w md os a inner s (physical l t) t).
  { destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Sep & _).
    destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
    destruct (chain_bounds _ _ _ _ _ _ Chain) as (_ & _ & T).
    eapply keep_frame_metadata; [exact Meta|lia|exact State|exact Active|reflexivity|exact Map|reflexivity|exact Bytes]. }
  constructor; [exact After| | | | | |exact (Scan After Meta)| | |].
  - intros x X. rewrite Bytes by (unfold BufferedFrame.window in X;lia). now apply Saved.
  - intros x L. rewrite Map. now apply Back.
  - eapply retained_change_by; eassumption.
  - eapply slot_demands; eassumption.
  - destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & Parents).
    change (suspended_demands w md c (physical l t) t K ro).
    assert (Swap : forall z, suspended_demands w md c (physical l z) z K ro <-> suspended_demands w md inner (physical l z) z K ro).
    { intro z. unfold suspended_demands. cbn zeta. unfold top_link in Top |- *. now rewrite TLS,Top. }
    apply Swap. apply (Swap u) in Wait.
    eapply local_callers; [exact Chain|exact Parents| |exact (here _ _ _ _ _ _ _ _ State)|exact Active|
      reflexivity|reflexivity|apply same_rows|exact Bytes|exact Meta|exact Wait].
    eapply higher_chain; [exact Chain|]. intros. apply Bytes. lia.
  - exact (eq_trans (proj2 (SelectRetained.entry_stable _ _ _ Preserve _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free).
  - intros K' New. apply Dest. eapply slot_demands; [| |exact New].
    + intros n k d InT Occ. symmetry. now apply (Slots n k d).
    + intros x M. destruct (Meta x M). now split.
  - exact (keep_private _ _ _ State Active Apart Alive Point Meta Words).
Qed.

(** We use the same register description on both paths. If the
    processor skips the call, it still has the old register values. *)
Lemma normalize u st : BufferedAccess.setup w md c inner ->
  active_frame w md os a inner s (mkLConfig (with_store (lc_frame l) st) (lc_callers l) (lc_mem l) (lc_fuel l)) u ->
  (forall h, h <> HReg HR10 -> h <> HReg HR11 -> st h = lf_store (lc_frame l) h) ->
  active_frame w md os a inner s (physical l u) u.
Proof.
  intros Ready State Eq. destruct (BufferedAccess.limits _ _ _ (BufferedAccess.public _ _ _ _ Ready)) as (_ & Sep & _).
  pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
  destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & TLS & Limit & _).
  destruct (suspended_at _ _ _ _ _ _ _ _ State) as (ls & Chain & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (High & Lim & T).
  eapply keep_frame_metadata; [intros; now split|lia|exact State| |reflexivity|reflexivity|reflexivity|unfold local_bytes; intros; reflexivity].
  destruct (here _ _ _ _ _ _ _ _ State) as (pl & rc & P & C & Homes & Frame).
  exists pl,rc. split; [exact P|]. split; [exact C|]. constructor; [|exact Frame].
  intros n k h M O. specialize (Homes _ _ _ M O).
  cbn [lc_frame with_store lf_store] in Homes. cbn [physical lc_frame with_store lf_store].
  destruct h as [r|d|]; [|unfold after_poll; rewrite <- Eq by discriminate; exact Homes|exact I].
  destruct Homes as [Kind Cell]. split; [exact Kind|]. destruct r; try reflexivity;
    cbn [after_poll]; rewrite <- Eq by discriminate; exact Cell.
Qed.

Lemma scratch_store K arrays u t : BufferedAccess.setup w md c inner -> pending_store K arrays u ->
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
  BufferedAccess.setup w md c inner -> pending_store K arrays u ->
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
       pose proof (BufferedAccess.public _ _ _ _ Ready) as G.
       pose proof (BufferedAccess.preserve _ _ _ G) as Preserve.
       pose proof (proj1 (BufferedAccess.private_root _ _ _ _ Ready)) as Below.
       destruct (BufferedAccess.private_root _ _ _ _ Ready) as (_ & _ & TLS & _).
       refine (local_map_by w md os a c inner s (physical l t) u t u pl rc K (Z.lt_le_incl _ _ Below) TLS (links _ _ _ _ _ _ _ _ (running _ _ _ State)) Preserve Origins Valid Fn Plan Ctx After Frame eq_refl
         Local eq_refl (metadata_at _ _ _ _ _ _ _ _ (retained _ _ _ State)) Meta _ _ (scanned _ _ _ State)).
       { eapply SelectAuxPrivate.private_arrays; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Meta|reflexivity|exact Heads|
           exact (area _ _ _ _ _ _ _ _ (running _ _ _ State) _ _ Plan Ctx)|].
         intros e Good _ Ne. unfold t. rewrite spill_other; [reflexivity|congruence|exact (slot_align _ _ _ _ Good)|exact (slot_align _ _ _ _ Slot)]. }
       intros e _ Al Away Old. eapply classified_more with (K:=K) (m:=lc_mem l); [exact Meta| |auto|].
       - intros y obj Keep At. split; [exact Keep|now exists obj].
       - unfold t. rewrite spill_other; [exact Old| |exact Al|exact (slot_align _ _ _ _ Slot)].
         intro Eq. subst e. exact (Away KAux (or_introl eq_refl) Aux). }
  exists pl,rc. split; [exact Plan|]. split; [exact Ctx|]. constructor.
  - intros n k h M O. specialize (Homes _ _ _ M O). destruct h as [r|e|]; try exact Homes.
    rewrite (Slots n k e M O). exact Homes.
  - apply frame_store; [exact Frame|exact (slot_clear _ _ _ _ Slot)].
Qed.
End Store.
