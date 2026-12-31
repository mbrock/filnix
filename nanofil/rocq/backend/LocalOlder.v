(** Promotion can map new heap pages, but the calling thread still
    owns its stack. We follow each saved [[origin]] and retain the
    objects named by the older slots in the extended memory. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Layout Amd64Word Amd64Memory Amd64Machine Amd64AuditRegisters
  Amd64AuditTransfer Located Gimso SelectRep SelectStack SelectInv SelectRuntime SelectRetained
  SelectMap SelectMapKeep SelectMapOuter SelectMapChain SelectMapMove SelectPromotion.
From Backend Require SelectFreeExit SelectSuspended SelectAuxRow.
Import ListNotations.
Local Open Scope Z_scope.
From Backend Require BufferedBase BufferedLoan PacketTransfer SelectPromotionRoots.
Section Public.
Variable public : function_call.
Lemma older w md c l u v K ro arrays more next flags :
  let s := call_machine public in let m := lc_mem l in
  BufferedBase.setup w md public c -> tls u = tls s -> helper_prefix public u -> callers_linked w (call_machine c) u u ->
  retained_on w md public l u K ro arrays -> mapped_slots w s K m u -> lock_state w (bytes u) (tls s) = released ->
  borrowed_storage w (PacketTransfer.physical public) helper u v -> thread_call 0 None u v -> extends K m ro more next flags ->
  callers_linked w (call_machine c) u v /\ mapped_slots w s more next v /\ top_link s v = top_link s u /\
  lock_state w (bytes v) (tls s) = released.
Proof.
  intros s m Ready TLS (Range & NZ & Low & ls & Prefix) Linked Held [Pages Words] Lock
    (_ & _ & _ & Free & Meta & Storage & _) [_ Head] (Grow & Handles & Regions).
  assert (Eq : top_link s u = top_link u u) by (unfold top_link; now rewrite TLS).
  assert (Same : top_link s v = top_link s u).
  { change (top_link u v = top_link u u) in Head. unfold top_link in *. now rewrite TLS in Head. }
  assert (More : forall b obj, K b -> object_region b (m_regions m) = Some obj ->
    more b /\ exists r, object_region b (m_regions next) = Some r).
  { intros b obj Keep At. split; [now apply Grow|exists obj; exact (proj1 (Regions _ _ At (or_introl Keep)))]. }
  rewrite Eq in Words. destruct (SelectFreeExit.helper_callers_by w (PacketTransfer.physical public) (call_machine c) u u v K more m next helper TLS ltac:(lia) eq_refl Linked Storage Meta
    (SelectPromotionRoots.no_hole _ _) More Handles ltac:(change (stack u <= stack s+8);fold s in Range;lia) Words) as [Links Slots].
  split; [exact Links|]. split.
  - split; [|now rewrite Same,Eq].
    eapply (helper_outer w public u v ls (word_at u (top_link s u+8))); [destruct (BufferedBase.callers _ _ _ (BufferedBase.public _ _ _ _ Ready)) as [roots Init];exact (proj1 (proj1 (proj1 (import_map _ _ _ _) Init)))|
      exact (links_held _ _ _ _ _ _ _ _ (outside_at _ _ _ _ _ _ _ _ Held))|exact Pages|
      exact (metadata_at _ _ _ _ _ _ _ _ Held)|exact Range|exact NZ|exact Low|exact Prefix|].
    intros p o Path. fold s in Path. rewrite Eq in Path.
    unfold frame_storage in Storage. cbn [PacketTransfer.physical call_machine] in Storage. fold s in Storage. rewrite <- TLS in Storage.
    destruct (proj1 Storage _ _ _ Path ltac:(pose proof (proj1 (Linked _ _ Path)); lia)) as (Link & Origin & All).
    split; [exact Link|]. split; [intro Ne; fold s in Ne; rewrite Eq in Ne; exact (Origin (or_introl Ne))|exact All].
  - split; [exact Same|]. rewrite <- Lock. apply Free. cbn. intuition discriminate.
Qed.
Lemma below w md c u v t K (more : tracked) m :
  let s := call_machine c in BufferedBase.setup w md public c -> tls u = tls s -> tls t = tls s ->
  stack t <= stack u <= stack s -> top_link s v = top_link s u -> top_link s t = top_link s v ->
  callers_linked w s u v -> mapped_slots w (call_machine public) K m v -> (forall b, K b -> more b) ->
  (forall k i, handles K k i -> handles more k i) ->
  mapped t = mapped v -> private_change s v t -> (forall p, stack u <= p -> bytes t p = bytes v p) ->
  callers_linked w s t t /\ mapped_slots w (call_machine public) more m t.
Proof.
  intros s Ready U T Range Head Top Linked (Pages & Words & Rows) Grow Handles Map Change Same.
  pose proof (BufferedBase.private_root _ _ _ _ Ready) as Pair.
  pose proof (private_metadata_by _ _ _ _ _ (BufferedBase.preserve _ _ _ (BufferedBase.public _ _ _ _ Ready)) (BufferedLoan.private _ _ _ _ Pair Change)) as Meta.
  assert (E : forall x, top_link (call_machine public) x = top_link s x) by (intro x; unfold top_link,s; now rewrite (proj1 (proj2 (proj2 Pair)))).
  assert (Eq : top_link s v = top_link u u) by (rewrite Head; unfold top_link; now rewrite U).
  split.
  - assert (New : callers_linked w s u t) by (eapply (keep_nodes_metadata w c u v t Meta Linked); intros p o x Node X; apply Same; pose proof (proj1 (Linked _ _ Node)); lia).
    assert (Entry : top_link t t = top_link u u) by (unfold top_link at 1; rewrite T; exact (eq_trans Top Eq)).
    unfold callers_linked. rewrite Entry. intros p o Link. destruct (New _ _ Link) as (Above & Apart & Other).
    split; [lia|]. split; [lia|exact Other].
  - split; [unfold outer_mapped; now rewrite Map|]. rewrite E,Top,Eq. rewrite E,Eq in Words,Rows.
    assert (Above : forall p o, frame_chain v (top_link u u) (word_at v (top_link u u+8)) p o ->
      stack u <= p /\ listed w o (word_at v o)).
    { intros p o Path. destruct (Linked _ _ Path) as (Low & _ & Listed & _). split; [lia|exact Listed]. }
    split.
    + eapply (words_above _ _ _ _ _ _ _ _ (stack u) Words); [exact Above|exact Same|exact Meta| |exact Handles].
      intros b obj Keep At. split; [now apply Grow|now exists obj].
    + eapply SelectAuxRow.arrays_above with (floor:=stack u); [pose proof (proj1 Pair); unfold s in *; lia| |exact Above|exact Same|exact Map|exact Meta].
      destruct Rows as [Rows Cover]. split; [|exact Cover]. intros p o Link.
      destruct (Rows _ _ Link) as [Bound Cells]. split; [exact Bound|]. intros i I.
      destruct (Cells i I) as (Good & Apart & Items). split; [exact Good|]. split; [exact Apart|].
      cbn zeta. intros NZ j J. eapply classified_more; [intros; now split| |exact Handles|exact (Items NZ j J)].
      intros b obj Keep At. split; [now apply Grow|now exists obj].
Qed.
End Public.
