(** A returning [[getter]] publishes both halves of its pointer when
    the caller holds no initialization lock. The cache then supplies
    the new [[root]] and its read-only permission. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Checks Amd64NativeHeap Located SelectRep SelectRuntime SelectRetained SelectGetter.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma classified w n g flag : imported_data w n = Some (g,flag) ->
  data_getter w (getter_symbol (name_text n)) = true.
Proof.
  unfold imported_data. destruct (existsb _ _) eqn:Listed; [|discriminate].
  intro Row. apply existsb_exists in Listed. destruct Listed as (x & Member & Eq).
  apply term_eqb_eq in Eq. subst x. unfold data_getter. apply Bool.andb_true_iff.
  split; [destruct (name_text n); reflexivity|]. apply existsb_exists. exists n. split; [exact Member|apply String.eqb_refl].
Qed.

Theorem imported_return w md rt c l v t K ro arrays n g flag :
  let name := getter_symbol (name_text n) in
  let o := if reg64_at v RSI =? 0 then word_at v (top v+8) else reg64_at v RSI in
  SelectRuntime.ready w md c -> helper_prefix c v ->
  honest w rt -> imported_data w n = Some (g,flag) -> valid_call w name v -> borrows w c name v ->
  call_helper rt name v = Some t -> retained_on w md c l v K ro arrays ->
  rooted w K v o (lc_mem l) -> lock_state w (bytes v) (tls v) = released ->
  exists (K' : SelectFootprint.tracked) (ro' : oid -> bool) arrays',
    growth (lc_mem l) K K' ro ro' /\ retained_on w md c l t K' ro' arrays' /\
    K' (global_id (payload_base g)) /\ native_root (lc_mem l) ro' (payload_base g) (object_cap (global_id (payload_base g)) flag).
Proof.
  intros name o Ready Prefix H Row Valid Loan Call State Roots Free.
  destruct (external_data_get _ _ H n g flag Row v t Valid Call) as (_ & _ & Survive & Publish & _).
  destruct (Survive K _ _ _ (history_at _ _ _ _ _ _ _ _ State) Roots (retained_heap _ _ _ _ _ _ _ _ State))
    as (Hist & _ & _ & _ & _ & _ & _ & Stable).
  assert (May : may_publish w name = true).
  { unfold may_publish. apply Bool.orb_true_iff. right. exact (classified _ _ _ _ Row). }
  destruct (publication _ _ _ _ _ _ _ _ _ name _ Ready H Valid Loan Call Prefix State
    May Hist (Stable c Loan (objects_at _ _ _ _ _ _ _ _ State))) as (K' & ro' & arr & More & Next).
  exists K',ro',arr. split; [exact More|]. split; [exact Next|].
  unfold imported_data in Row. destruct (existsb _ _) eqn:Listed; [|discriminate].
  pose proof (linked_data _ _ H _ _ _ Row) as Link. rewrite Listed in Link. destruct Link as [Range _].
  destruct (Publish Free) as (_ & _ & Left & Right).
  destruct (data_at _ _ _ _ _ _ _ _ Next _ _ _ Row) as (_ & _ & Pair).
  destruct (Pair ltac:(lia) ltac:(lia)) as (_ & _ & Kept & RO & obj & Found & _).
  split; [exact Kept|]. rewrite <- RO. exact (RegionRoot _ _ _ _ Found).
Qed.
