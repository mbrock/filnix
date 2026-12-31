(** A function can trigger garbage collection while its caller waits
    for it to return. We show that the collector can still find the
    caller's pointers after the machine enters another file. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import SelectFootprint Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64File Located LocatedAllocation Gimso
  SelectRep SelectStack SelectRuntime SelectRetained SelectInv SelectProjection.
From Backend Require SelectSuspended SelectCold SelectFramedSafety SelectMapActive SelectMapMove SelectMapStack SelectAuxRow.
Local Open Scope Z_scope.

Theorem thunk_roots w md rt c l entry child cs ls K ro arrays :
  let base := call_machine c in let low := limit base - stack_slack in
  validated md -> plain_module md -> no_dropped_reads md -> ready w md c -> honest w rt ->
  chain md base cs entry entry ls -> Forall2 (SelectSuspended.caller md rt entry) cs ls ->
  callers_linked w base entry entry -> backed c entry -> retained_on w md c l entry K ro arrays ->
  SelectMap.mapped_slots w base K (lc_mem l) entry ->
  lock_state w (bytes entry) (tls base) = released -> Forall2 (waiting w md K (lc_mem l) ro entry) cs ls ->
  low + 8 <= stack child <= stack entry -> tls child = tls base -> mapped child = mapped entry ->
  (forall p, p < low \/ stack entry <= p -> bytes child p = bytes entry p) ->
  chain md base cs entry child ls /\ top_link base child = top_link entry entry /\
  callers_linked w base child child /\ backed c child /\ retained_on w md c l child K ro arrays /\
  lock_state w (bytes child) (tls base) = released /\ Forall2 (waiting w md K (lc_mem l) ro child) cs ls /\
  (waiting_arrays w md K (lc_mem l) ro child cs ls ->
   registered w child ls (local_projection md cs ls (lc_mem l) base child)) /\
  SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8).
Proof.
  intros base low Valid Plain Reads Ready Honest Chain Saved Linked Back Heap (Pages & Words & Aux) Free Roots Range Thread Map Same.
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Upper & Bound & TLS).
  pose proof (limit_apart _ _ _ _ _ _ _ Ready Chain) as Apart.
  assert (Change : private_change base entry child).
  { intros p P. unfold low in *. split; [apply Same; lia|now rewrite Map]. }
  pose proof (private_metadata _ _ _ _ _ Ready Change) as Meta.
  assert (Head : top_link base child = top_link entry entry).
  { unfold top_link. rewrite TLS. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
    apply Same. unfold low. lia. }
  assert (Eq : top child = top entry) by (change (top_link child child = top_link entry entry);
    unfold top_link in *; now rewrite Thread).
  pose proof (higher_chain _ _ _ _ _ _ child Chain ltac:(intros; apply Same; lia)) as New.
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ child Chain Saved ltac:(intros; apply Same; lia)) as Callers.
  pose proof (keep_links _ _ _ _ _ child Ready Linked Change ltac:(intros; apply Same; lia)) as Links.
  assert (Linked' : callers_linked w base child child).
  { unfold callers_linked in *. change (top_link child child = top_link entry entry) in Eq.
    rewrite Eq. intros p o Seen. destruct (Links p o Seen) as (A & B & Rest). rewrite Thread. intuition lia. }
  assert (Map' : backed c child) by (unfold backed; now rewrite Map).
  pose proof (retained_change _ _ _ _ _ _ _ _ _ Ready Heap Map Change) as Heap'.
  pose proof (waiting_temps_change _ _ _ _ _ _ _ _ _ _ child (lc_mem l) Chain Roots eq_refl Meta
    ltac:(intros; apply Same; lia)) as All.
  refine (conj New (conj Head (conj Linked' (conj Map' (conj Heap' (conj _ (conj All _))))))).
  - exact (eq_trans (proj2 (private_stable _ _ _ Ready _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free).
  - enough (Shape : SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8)).
    { split; [|exact Shape]. refine (projected_trace w md rt c l cs entry child ls K ro arrays Valid Plain Reads Ready Honest Map'
        New (proj2 Range) Eq Callers (proj1 Range) Heap' _ All).
      change (top child) with (top_link child child). unfold top_link. rewrite Thread. exact (proj1 (proj2 (proj2 Shape))). }
    assert (Floor : limit base - stack_slack <= stack entry+8) by (unfold low in Range; lia).
    unfold SelectFramedSafety.context_slots. rewrite Head. split.
    + pose proof (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ Valid Ready (linked_origins _ _ Honest) Map'
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap'))
        ltac:(unfold SelectMap.outer_mapped; now rewrite Map) (metadata_at _ _ _ _ _ _ _ _ Heap') New Callers Floor) as Scan.
      rewrite TLS in Scan. eapply SelectMapStack.lower_floor; [|exact Scan]. lia.
    + destruct (SelectMapActive.caller_shape _ _ _ _ _ _ _ _ Valid Ready (linked_origins _ _ Honest) Back
        (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Pages (metadata_at _ _ _ _ _ _ _ _ Heap) Chain Saved Floor) as [_ Scan].
      unfold top_link in Words,Aux. rewrite <- TLS in Words,Aux. split.
      2: { eapply SelectAuxRow.arrays_above with (floor:=stack entry+8); [lia|exact Aux| |intros; apply Same; lia|exact Map|exact Meta].
           intros p o Path. destruct (Scan _ _ Path) as (Lo & _ & _ & _ & _ & _ & List & _). auto. }
      eapply SelectMapMove.words_above with (floor:=stack entry+8); [exact Words| |intros; apply Same; lia|exact Meta| |auto].
      * intros p o Path. destruct (Scan _ _ Path) as (Lo & _ & _ & _ & _ & _ & List & _). auto.
      * intros x obj Keep At. split; [exact Keep|now exists obj].
Qed.

(** An imported function inherits older callers from other files.
    We follow the new links down to the old head and read each old
    slot at its original address. *)
Definition snapshot md cs ls parent c D (loan : Z -> Prop) K :=
  let fresh := local_projection md cs ls (call_memory c) (call_machine parent) (call_machine c) in
  capture (fun x => private D x \/ (private fresh x /\ ~ loan x))
    (fun x cap => SelectRuntime.roots D x cap \/ SelectRuntime.roots fresh x cap)
    (fun b => hidden D b \/ hidden fresh b) c K.

Lemma suspend_numbered md cs ls parent c D w K m ro arrays chain_tail (loan : Z -> Prop) :
  let s := call_machine parent in let v := call_machine c in
  ready w md parent -> numbered_roots D w s -> holds D w parent m v K ro arrays -> metadata_kept w s v ->
  top v <> 0 -> linked_prefix v (top s) (word_at v (top v)) chain_tail ->
  registered w v ls (local_projection md cs ls (call_memory c) s v) ->
  (forall p cap, SelectRuntime.roots (local_projection md cs ls (call_memory c) s v) p cap -> forall x, p <= x < p+8 -> ~ loan x) ->
  numbered_roots (snapshot md cs ls parent c D loan K) w v.
Proof.
  intros s v Ready Old [Same _ _ Links] Meta NZ Tail New Away p cap [Older|Fresh].
  - destruct (Old _ _ Older) as (Span & Access & Find).
    split; [intros x X; left; now apply Span|]. split.
    + apply all_mapped_spec. intros i I.
      rewrite (proj2 (Same _ (Span (p+i) ltac:(change (0 <= i < 8) in I; lia)))).
      exact (proj1 (all_mapped_spec _ _ _) Access i I).
    + assert (Eq : word_at v p = word_at s p).
      { apply read_at_agree. intros i I. apply Same,Span. change (0 <= i < 8) in I. lia. }
      rewrite Eq. intro Nonzero. destruct (Find Nonzero) as
        [(a & o & i & Link & Listed & Ord & At)|(a & o & i & j & Link & Listed & I & Nonnull & J & At)].
      2: { right. destruct (SelectCollect.numbered_array w md parent v a o i j Ready Links Meta Link Listed I Nonnull J)
             as (List & Idx & _ & SameSlot & Range).
           exists a,o,i,j. split; [exact (surviving_chain _ _ _ (saved_origin v) _ Links NZ Tail _ _ Link)|].
           split; [exact List|]. split; [exact Idx|]. cbn zeta. rewrite SameSlot. auto. }
      left.
      destruct (SelectCold.slot_counts _ _ _ _ _ Meta Listed Ord) as [Info Now].
      exists a,o,i. split; [exact (surviving_chain _ _ _ (saved_origin v) _ Links NZ Tail _ _ Link)|].
      split; [now rewrite Info|auto].
  - destruct (New _ _ Fresh) as (Span & Access & a & o & i & InList & Link & Nonzero & Listed & Index).
    split.
    + intros x X. right. split; [replace x with (p+(x-p)) by lia; apply Span; lia|exact (Away _ _ Fresh x X)].
    + split; [exact Access|]. intro. destruct Index as [Ord|[I [NZ' (j & J & At)]]].
      * left. exists a,o,i. auto.
      * right. exists a,o,i,j. auto 6.
Qed.

Definition local_rows md cs ls m K base entry :=
  (forall b, saved_row cs b -> ~ K b /\ exists e,
    object_region b (m_regions m) = Some (mkRegion b e Stack Live)) /\
  (forall p cap, aux_slot_of md cs ls m p cap -> stack entry+8 <= p <= stack base).

Lemma empty_rows md cs ls m K base entry : (forall b, ~ saved_row cs b) -> local_rows md cs ls m K base entry.
Proof.
  intro Empty. split; [intros b B; now destruct (Empty b B)|].
  intros p cap (k & lf & pd & q & pl & rc & x & n & b & obj & root & j & At & _ & _ & _ & Decl & Get & _).
  exfalso. apply (Empty b). exists k,lf,pd,x,n. auto.
Qed.

(** The new slots all lie above the space that the thunk lends to
    the callee. Older slots lie above this file's entry stack pointer. *)
Lemma register_call w md c inner l cs entry link ls K ro arrays (loan : Z -> Prop) :
  let base := call_machine c in let child := call_machine inner in
  let D := snapshot md cs (link::ls) c inner (registered_frame w) loan K in
  ready w md c -> retained_on w md c l child K ro arrays ->
  chain md base cs entry child (link::ls) -> top_link base child = top_link entry entry ->
  Forall2 (waiting w md K (lc_mem l) ro child) cs (link::ls) ->
  call_memory inner = lc_mem l -> local_rows md cs (link::ls) (lc_mem l) K base entry ->
  registered w child (link::ls) (local_projection md cs (link::ls) (lc_mem l) base child) ->
  limit base - stack_slack <= stack child <= stack entry -> tls child = tls base ->
  (forall x, loan x -> x < stack entry + 8 \/ lent c x) ->
  (forall x, stack entry + 8 <= x < stack base + 8 -> ~ loan x) ->
  (exists thread, forall x, private D x -> stack child+8 <= x < stack thread+8 /\ ~ loan x) /\ numbered_roots D w child /\
  (forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) ->
    x < address g \/ address g+16 <= x) /\
  (forall b, hidden D b -> ~ K b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions (lc_mem l)) = Some (mkRegion b e Stack Live).
Proof.
  intros base child D Ready Heap Chain Top All Mem [Rows Bounds] New Range TLS Loan Away.
  rewrite <- Mem in New,Bounds.
  destruct (registered_entry _ _ _ Ready) as (_ & _ & Old & Numbers & _).
  destruct (registered_confined _ _ _ Ready) as (thread & Upper & Bound).
  pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)) as High. fold base in Upper.
  split.
  { exists thread. intros x [Older|[Fresh Skip]].
    - destruct (Bound _ Older) as [Span Skip]. fold base in Span. split; [fold child; lia|].
      intro Lent. destruct (Loan x Lent) as [Low|Thread]; [lia|now apply Skip].
    - change (stack child+8 <= x < stack base+8) in Fresh. split; [fold child; lia|exact Skip]. }
  split.
  - pose proof (chain_links _ _ _ _ _ _ Chain) as Prefix. rewrite <- Top in Prefix.
    replace (top_link base child) with (top_link child child) in Prefix by (unfold top_link; now rewrite TLS).
    destruct Prefix as [Eq [NZ Tail]]. change (top child = link) in Eq. subst link.
    refine (suspend_numbered md cs _ c inner _ w K _ ro arrays ls loan Ready Numbers
      (outside_at _ _ _ _ _ _ _ _ Heap) (metadata_at _ _ _ _ _ _ _ _ Heap) NZ Tail New _).
    intros p cap [Fresh|Fresh] x X; apply Away.
    + pose proof (proj1 (projected_words _ _ _ _ _ _ _ _ _ _ Chain All p cap Fresh)) as Slot. lia.
    + specialize (Bounds _ _ Fresh). lia.
  - split.
    2: { split; intros b [B|Fresh].
         - exact (rows_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap) b B).
         - exact (proj1 (Rows b Fresh)).
         - exact (hidden_at _ _ _ _ _ _ _ _ Heap b B).
         - exact (proj2 (Rows b Fresh)). }
    intros x [Older|[Fresh _]]; [exact (proj2 (Old x Older))|].
    change (stack child+8 <= x < stack base+8) in Fresh. intros n g flag Row.
    destruct (Z_lt_ge_dec x (address g)); [now left|]. destruct (Z_lt_ge_dec x (address g+16)); [|right; lia].
    exfalso. apply (proj2 (proj2 (initial_data _ _ _ Ready) n g flag Row x ltac:(lia))). left. fold base. lia.
Qed.
