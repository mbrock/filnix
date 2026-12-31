(** A variadic call copies its [[snapshot]] to the heap. To show that
    the copy leaves space for locals, we consider the same machine
    with a local object already occupying that space. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime Semantics Identity.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks SelectTerms SelectRep SelectHeap SelectFootprint SelectRuntime SelectLocalSpace SelectLocalRoots SelectBank.
From Backend Require Import Amd64Published.
From Backend Require SelectVariadicStep.
Import ListNotations.
Local Open Scope Z_scope.

Lemma promote_room w K m ro arrays v t xs lo hi n :
  let b := reg64_at t RAX in
  stable w ->
  fst (local_space w) <= lo -> snd (local_space w) = hi ->
  room (lo,hi) m n -> freed_empty (m_regions m) ->
  reg64_at v RSI = 8 * Z.of_nat (List.length xs) -> forallb snapshot_word xs = true ->
  (forall i x, nth_error xs i = Some x -> packet_word K m ro v i x) -> packet_roots w K v m xs ->
  represents_memory w v m -> heap_on K m ro arrays v -> promote w v t ->
  room (lo,hi) (SelectVariadicStep.promoted m xs b) n.
Proof.
  intros b Stable Start End Room Empty Size Words Cells Roots Hist Heap Effect.
  destruct xs as [|x rest]; [exact Room|]. set (xs := x::rest) in *.
  destruct (Z_lt_dec 0 n) as [Pos|Zero].
  2: { destruct Room as (P & A & F & D & _). repeat split; try assumption; intros; lia. }
  pose proof (clean_fresh lo hi m n n Room Pos ltac:(lia)) as Fresh.
  destruct Room as (P & A & F & D & Clean).
  set (u := allocated m (local_req n) lo). set (J := Track (fun i => K i /\ i <> new_id m lo) (handles K)).
  assert (Alt : represents_memory w v u).
  { exact (Stable v m _ Hist (local_begin _ _ lo n Start ltac:(lia) ltac:(lia) ltac:(lia) Fresh)). }
  assert (Keep : forall i obj, object_region i (m_regions m) = Some obj ->
    object_region i (m_regions u) = Some obj /\ i <> new_id m lo).
  { intros. apply old_region; [apply unused_id|assumption]. }
  assert (Trace : forall i, traced w K v (saved_origin v) m i -> traced w J v (saved_origin v) u i).
  { intros i Path. induction Path as [d Slot|d Aux|key g f Cache Pub|d r a i target Path IH Member At Ptr Cap Hit Life].
      + now apply direct.
      + now apply auxiliary.
      + eapply registered; eassumption.
      + eapply through_shadow; [exact IH|exact (conj Member (proj2 (Keep _ _ At)))|exact (proj1 (Keep _ _ At))|exact Ptr| |exact (proj1 (Keep _ _ Hit))|exact Life].
        unfold u. rewrite (proj2 (outside_local _ _ _ Fresh Empty _ _ a At ltac:(unfold pointer_position in Ptr; lia))). exact Cap. }
  assert (Carry : forall i, carried K v m xs i -> carried J v u xs i).
  { intros i Path. induction Path as [k p i At Cap Word|d r a i target Path IH Member At Ptr Cap Hit Life].
      + eapply packet_root; eassumption.
      + eapply packet_edge; [exact IH|exact (conj Member (proj2 (Keep _ _ At)))|exact (proj1 (Keep _ _ At))|exact Ptr| |exact (proj1 (Keep _ _ Hit))|exact Life].
        unfold u. rewrite (proj2 (outside_local _ _ _ Fresh Empty _ _ a At ltac:(unfold pointer_position in Ptr; lia))). exact Cap. }
  assert (R : packet_roots w J v u xs).
  { destruct Roots as (Auth & Marks & Objects). split; [exact Auth|]. split.
    2: { intros i obj InJ Found. apply (known m lo n K _ _ InJ) in Found.
         destruct (Objects _ _ (proj1 InJ) Found); [left; now apply Trace|right; now apply Carry]. }
    intros k i Held. destruct (Marks k i Held) as [[Slot|[Aux|(d & r & a & Path & Member & At & Life & Ptr & Cap)]]|[Cell|(d & r & a & Path & Member & At & Life & Ptr & Cap)]].
    - left. now left.
    - left. right. now left.
    - left. right. right. exists d,r,a. split; [now apply Trace|].
      split; [exact (conj Member (proj2 (Keep _ _ At)))|]. split; [exact (proj1 (Keep _ _ At))|].
      split; [exact Life|]. split; [exact Ptr|]. unfold u. rewrite (proj2 (outside_local _ _ _ Fresh Empty _ _ a At ltac:(unfold pointer_position in Ptr; lia))). exact Cap.
    - right. now left.
    - right. right. exists d,r,a. split; [now apply Carry|].
      split; [exact (conj Member (proj2 (Keep _ _ At)))|]. split; [exact (proj1 (Keep _ _ At))|].
      split; [exact Life|]. split; [exact Ptr|]. unfold u. rewrite (proj2 (outside_local _ _ _ Fresh Empty _ _ a At ltac:(unfold pointer_position in Ptr; lia))). exact Cap. }
  assert (C : forall i z, nth_error xs i = Some z -> packet_word J u ro v i z).
  { intros i z At. specialize (Cells _ _ At). destruct z; try exact Cells. split; [exact (proj1 Cells)|].
    apply old_lower; [apply unused_id|exact (proj2 Cells)]. }
  assert (H : heap_on J u ro arrays v) by (apply old_heap; [apply unused_id|exact Fresh|exact Empty|exact Heap]).
  destruct Effect as [_ [_ Effect]]. rewrite Size in Effect.
  assert (NZ : (8 * Z.of_nat (List.length xs) =? 0) = false) by (apply Z.eqb_neq; unfold xs; cbn [List.length]; lia).
  rewrite NZ in Effect. destruct (Effect _ _ _ _ _ Alt H eq_refl C R) as (Grant & _).
  destruct Grant as (_ & _ & _ & Apart).
  specialize (Apart (new_id m lo) (mkRegion (new_id m lo) (lo+n) Stack Live)
    ltac:(cbn [u allocated m_regions object_region r_id]; now rewrite oid_eqb_refl) eq_refl).
  set (q := SelectVariadicStep.packet_request xs) in *.
  change ((b =? lo) || ((b <? lo+n) && (lo <? b + req_extent q)) = true -> false = true)%bool in Apart.
  rewrite Bool.orb_true_iff,Bool.andb_true_iff,Z.eqb_eq,!Z.ltb_lt in Apart.
  assert (Separate : ~ (b = lo \/ b < lo+n /\ lo < b + req_extent q)) by (intro Hit; discriminate (Apart Hit)).
  assert (Extent : 0 <= req_extent q).
  { change (0 <= (8*Z.of_nat (List.length xs) + 15) / 16 * 16). apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
  split; [exact P|]. split; [exact A|]. split; [exact F|]. split; [exact D|].
  intros a Range i r At Life.
  change (object_region i (m_regions (snapshot_values xs b (allocated m q b))) = Some r) in At.
  rewrite snapshot_values_regions in At.
  cbn [allocated m_regions object_region r_id] in At. destruct (oid_eqb (new_id m b) i) eqn:E.
  - apply oid_eqb_eq in E. subst i. injection At as <-. change (a < b \/ b < a /\ b + req_extent q <= a). lia.
  - rewrite lookup_retire in At. destruct (object_region i _) as [s|] eqn:Old; [|discriminate]. injection At as <-.
    change (r_life (retire q b s) = Live) in Life. change (a < addr i \/ addr i < a /\ r_end (retire q b s) <= a).
    unfold retire in *. destruct (victim q b s); [discriminate|exact (Clean a Range i s Old Life)].
Qed.
