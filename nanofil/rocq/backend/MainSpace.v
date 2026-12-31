(** The image has one live region. Its header fixes the address of
    its shadow array, and both lie below the stack loan. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64Aux Amd64Published
  SelectRep SelectHeap SelectFootprint SelectRuntime SelectTerms ImageViews SelectCrossEdge.
From Backend Require PacketRoot BufferedOrigin.
From Backend Require Import MainFiles MainReplay MainCells.
Import ListNotations.
Local Open Scope Z_scope.
Definition W0 := at_file V root.
Lemma start : history initial mem0.
Proof.
  constructor; [|reflexivity|intros x [->| ->]; vm_compute; easy].
  intros x X. split; [reflexivity|]. change ((x <? 2^47-16) = true). apply Z.ltb_lt. unfold fixed in X. lia.
Qed.
Lemma word v m a : history v m -> (forall x, a <= x < a+8 -> fixed x) ->
  accessible S64 a v = true /\ word_at v a = word_at initial a.
Proof.
  intros Hist X. split.
  - apply all_mapped_spec. intros i I. change (0 <= i < 8) in I. exact (proj2 (fixed_bytes _ _ Hist _ (X (a+i) ltac:(lia)))).
  - apply read_at_agree. intros i I. change (0 <= i < 8) in I. exact (proj1 (fixed_bytes _ _ Hist _ (X (a+i) ltac:(lia)))).
Qed.
Lemma only m i r : m_regions m = m_regions mem0 -> object_region i (m_regions m) = Some r -> i = argv /\ r = region0.
Proof.
  intros H. rewrite H. change ((if oid_eqb argv i then Some region0 else None) = Some r -> i = argv /\ r = region0).
  destruct (oid_eqb argv i) eqn:E; [apply oid_eqb_eq in E; intros [= <-]; auto|discriminate].
Qed.
Lemma retained v m K ro arr i r : history v m -> heap_on K m ro arr v -> K i ->
  object_region i (m_regions m) = Some r -> i = argv /\ r = region0 /\ arr i = 12416.
Proof.
  intros Hist Heap Ki At. destruct (only _ _ _ (region_list _ _ Hist) At) as [-> ->].
  split; [reflexivity|]. split; [reflexivity|]. rewrite <- (proj2 (array_on _ _ _ _ _ Heap _ _ Ki At)).
  change (word_at v 12280 mod 2^48 = 12416). rewrite (proj2 (word v m 12280 Hist ltac:(unfold fixed; intros; lia))). reflexivity.
Qed.
Lemma positions a : pointer_position 12288 region0 a -> a = 12288 \/ a = 12296.
Proof. intros P. change (12288 <= a /\ a+8 <= 12304 /\ a mod 8 = 0) in P. pose proof (Z.div_mod a 8 ltac:(lia)). lia. Qed.
Lemma stack_space : PacketRoot.stack_space W0 (BufferedOrigin.lender first).
Proof.
  intros v m Hist K ro arr Heap Auth x [Lo _]. change (98304 <= x) in Lo. split; [|split].
  - intros i r Ki At. destruct (retained _ _ _ _ _ _ _ Hist Heap Ki At) as (-> & -> & Arr).
    split; [right; change (12304 <= x); lia|]. split.
    + intros [_ X]. rewrite Arr in X. change (12416 <= x < 12416 + (12304-12288)) in X. lia.
    + intros a q (r & A & P & _ & Even & Tag). rewrite At in A. injection A as <-.
      rewrite Arr in Tag. change (read_at S64 (bytes v) (12416+(a-12288)) = q+1) in Tag.
      pose proof (positions _ P). destruct (shadows _ _ Hist (12416+(a-12288)) ltac:(lia)) as [Parity _].
      rewrite Tag in Parity. pose proof (Z.div_mod q 16 ltac:(lia)). pose proof (Z.div_mod (q+1) 2 ltac:(lia)). lia.
  - intros lw cap (i & r & a & Ki & At & P & _ & E & _).
    destruct (retained _ _ _ _ _ _ _ Hist Heap Ki At) as (-> & -> & Arr). rewrite Arr in E.
    change (resolved v (read_at S64 (bytes v) (12416+(a-12288))) = lw) in E.
    pose proof (positions _ P). destruct (shadows _ _ Hist (12416+(a-12288)) ltac:(lia)) as [Even Hi].
    unfold resolved in E. rewrite Even,Z.eqb_refl in E. lia.
  - intros (k & i & Held & _). exact (Auth k i Held).
Qed.
