(** A [[thunk]] writes the argument packet into the thread record before
    it calls another adapter. The collector must still find the suspended
    frames, and the outer adapter must recover its saved registers. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Machine Steps Dominance.
From Backend Require Import Amd64Word Amd64Machine Amd64Memory Amd64Flow Amd64File Located LocatedAllocation Gimso
  SelectRep SelectStack SelectRuntime SelectRetained SelectInv SelectProjection SelectMap SelectMapLocal SelectMapOuter.
From Backend Require SelectSuspended SelectFramedSafety SelectPoll RootSaved RootTrace RootScan
  PacketRoot ProviderRoot ColdOrigin SelectNamedSend.
Local Open Scope Z_scope.

(** The packet can change bytes above the stack. We use the frame maps
    to show that no saved root occupies one of those bytes. *)
Theorem sent_links_by w md rt c root l entry child cs ls K ro arrays :
  let base := call_machine c in let private := call_machine root in let low := limit base - stack_slack in
  validated md -> plain_module md -> no_dropped_reads md -> RootSaved.setup w md c root -> honest w rt ->
  chain md private cs entry entry ls -> Forall2 (SelectSuspended.caller md rt entry) cs ls ->
  callers_linked w private entry entry -> PacketRoot.backed c entry -> retained_on w md c l entry K ro arrays ->
  mapped_slots w base K (lc_mem l) entry ->
  lock_state w (bytes entry) (tls base) = released -> Forall2 (waiting w md K (lc_mem l) ro entry) cs ls ->
  low + 8 <= stack child -> stack child + 8 <= stack entry - 24 -> mapped child = mapped entry ->
  (forall p, ~ cc private p -> p < limit private - stack_slack \/ stack entry <= p -> bytes child p = bytes entry p) ->
  tls child = tls private ->
  chain md private cs entry child ls /\ top_link base child = top_link entry entry /\
  callers_linked w private child child /\ PacketRoot.backed c child /\ retained_on w md c l child K ro arrays /\
  lock_state w (bytes child) (tls base) = released /\ Forall2 (waiting w md K (lc_mem l) ro child) cs ls /\
  (waiting_arrays w md K (lc_mem l) ro child cs ls ->
   registered w child ls (local_projection md cs ls (lc_mem l) base child)) /\
  SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8) /\
  (forall x, RootSaved.window c root x -> bytes child x = bytes entry x).
Proof.
  intros base private low Valid Plain Reads Ready Honest Chain Saved Linked Back Heap (Pages & Words & Aux) Free Roots Range
    Below Map Bytes Thread.
  pose proof (RootSaved.ready _ _ _ _ Ready) as G.
  pose proof (ProviderRoot.below _ _ (RootSaved.root _ _ _ _ Ready)) as Less.
  destruct (RootSaved.root _ _ _ _ Ready) as (_ & (_ & _ & _ & _ & T & Lim & _) & _).
  destruct (RootSaved.limits _ _ _ _ Ready) as (_ & Apart & _).
  destruct (chain_bounds _ _ _ _ _ _ Chain) as (Upper & Bound & TLS).
  fold private base in T,Lim,Less,Thread,Bytes,Apart. rewrite T in Thread,TLS.
  unfold cc in Bytes. rewrite T,Lim in Bytes. fold (cc base) in Bytes.
  assert (Same : forall x, stack entry <= x < stack base + 8 -> bytes child x = bytes entry x).
  { intros x X. apply Bytes; [|lia]. intro Hit. apply (proj2 (proj2 (PacketRoot.Generic.initial_cc _ _ _ G) x Hit)). fold base. unfold low in *. lia. }
  assert (Change : private_change base entry child).
  { intros p P. unfold low in *. split; [apply Bytes; intuition lia|now rewrite Map]. }
  pose proof (ColdOrigin.source_preservation w md c (proj2 (ColdOrigin.source_entry _ _ _) (or_intror G))) as Pres.
  pose proof (private_metadata_by _ _ _ _ _ Pres Change) as Meta.
  assert (Head : top_link base child = top_link entry entry).
  { unfold top_link. rewrite TLS. apply read_at_agree. intros i I. change (0 <= i < 8) in I.
    apply Bytes; [unfold cc,cc_at|unfold low in *]; lia. }
  assert (Eq : top child = top entry) by (change (top_link child child = top_link entry entry); unfold top_link in *; now rewrite Thread).
  pose proof (SelectPoll.suspended_bytes _ _ _ _ _ _ child Chain ltac:(intros; apply Same; lia)) as New.
  pose proof (SelectSuspended.keep_callers _ _ _ _ _ _ _ child Chain Saved ltac:(intros; apply Same; lia)) as Callers.
  pose proof (RootScan.suspended_shape w md rt root c cs entry entry ls (stack entry+8) Valid Ready (linked_origins _ _ Honest) Back
    (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap)) Pages (metadata_at _ _ _ _ _ _ _ _ Heap) Chain Saved
    ltac:(fold base;unfold low in *;lia) ltac:(fold base;unfold thread_reserve,low in *;lia)) as [Shape _].
  assert (Links : callers_linked w private entry child).
  { refine (keep_nodes_metadata w root entry entry child Meta Linked _).
    intros p o x Path X. destruct (proj2 Shape _ _ Path) as (Lo & _ & _ & [[_ Away] _] & _). apply Bytes; [apply Away|];lia. }
  assert (Linked' : callers_linked w private child child).
  { unfold callers_linked in *. change (top_link child child = top_link entry entry) in Eq.
    rewrite Eq. intros p o Seen. destruct (Links p o Seen) as (A & B & Rest). rewrite Thread. intuition lia. }
  assert (Map' : PacketRoot.backed c child) by (unfold PacketRoot.backed; now rewrite Map).
  pose proof (retained_change_by _ _ _ _ _ _ _ _ _ Pres Heap Map Change) as Heap'.
  pose proof (waiting_temps_change _ _ _ _ _ _ _ _ _ _ child (lc_mem l) Chain Roots eq_refl Meta ltac:(intros; apply Same; lia)) as All.
  refine (conj New (conj Head (conj Linked' (conj Map' (conj Heap' (conj _ (conj All _))))))).
  - exact (eq_trans (proj2 (entry_stable _ _ _ Pres _ _ _ (history_at _ _ _ _ _ _ _ _ Heap) Change)) Free).
  - assert (Scan : SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8)).
    { unfold SelectFramedSafety.context_slots. rewrite Head.
      unfold top_link in Words,Aux. rewrite <- TLS in Words,Aux.
      split.
      + refine (proj1 (RootScan.suspended_shape w md rt root c cs entry child ls _ Valid Ready (linked_origins _ _ Honest) Map'
          (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Heap')) _ (metadata_at _ _ _ _ _ _ _ _ Heap') New Callers _ _));
          [unfold outer_mapped; now rewrite Map|fold base;unfold low in *;lia|fold base;unfold thread_reserve,low in *;lia].
      + split.
        * apply saved_map with (u:=entry); [split; [rewrite TLS;exact Shape|exact Words]|exact Meta|].
          intros p P _ Hit. apply Bytes; [unfold cc in Hit; now rewrite TLS in Hit|lia].
        * eapply private_aux; [|exact Shape|exact Aux|exact Meta|exact Map|intros; apply Bytes;auto;lia]. lia. }
    split.
    + refine (RootTrace.projected_trace w md rt c root l cs entry child ls K ro arrays Valid Plain Reads Ready Honest Map'
        New ltac:(lia) Eq Callers Range Heap' _ All).
      change (top child) with (top_link child child). unfold top_link. rewrite Thread. exact (proj1 (proj2 (proj2 Scan))).
    + split; [exact Scan|]. intros x X. unfold RootSaved.window in X. fold base private in X. apply Same. lia.
Qed.

(** A named call supplies the stack bounds and byte equalities in the
    receipt for its argument packet. *)
Theorem sent_links w md rt c root l entry child cs ls K ro arrays alloc R args xs addr :
  let base := call_machine c in let private := call_machine root in let low := limit base - stack_slack in
  validated md -> plain_module md -> no_dropped_reads md -> RootSaved.setup w md c root -> honest w rt ->
  chain md private cs entry entry ls -> Forall2 (SelectSuspended.caller md rt entry) cs ls ->
  callers_linked w private entry entry -> PacketRoot.backed c entry -> retained_on w md c l entry K ro arrays ->
  mapped_slots w base K (lc_mem l) entry ->
  lock_state w (bytes entry) (tls base) = released -> Forall2 (waiting w md K (lc_mem l) ro entry) cs ls ->
  low + 8 <= stack child -> SelectNamedSend.sent root entry alloc R args xs addr child ->
  chain md private cs entry child ls /\ top_link base child = top_link entry entry /\
  callers_linked w private child child /\ PacketRoot.backed c child /\ retained_on w md c l child K ro arrays /\
  lock_state w (bytes child) (tls base) = released /\ Forall2 (waiting w md K (lc_mem l) ro child) cs ls /\
  (waiting_arrays w md K (lc_mem l) ro child cs ls ->
   registered w child ls (local_projection md cs ls (lc_mem l) base child)) /\
  SelectFramedSafety.context_slots w base K (lc_mem l) child (stack child+8) /\
  (forall x, RootSaved.window c root x -> bytes child x = bytes entry x).
Proof.
  intros base private low Valid Plain Reads Ready Honest Chain Saved Linked Back Heap Slots Free Roots Range
    (_ & _ & (_ & Below & _) & Map & Bytes & _ & Thread & _).
  exact (sent_links_by w md rt c root l entry child cs ls K ro arrays Valid Plain Reads Ready Honest Chain Saved Linked Back
    Heap Slots Free Roots Range Below Map Bytes Thread).
Qed.
