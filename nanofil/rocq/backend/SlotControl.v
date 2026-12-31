(** A caller slot can keep a handle alive when no shadow names it.
    Reloading a freed object's original lower must leave that handle
    intact, even when the two headers are consecutive. *)
From Stdlib Require Import ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Machine Amd64Checks SelectFootprint
  SelectRep SelectRuntime SelectShadowKeep.
Local Open Scope Z_scope.

Lemma slot_retained w s old m ro arrays v origin b obj k i :
  let K := scanned w old v origin m in
  handles old k i -> traced_slot w v origin (addr i) ->
  private_heap s K m ro arrays v -> protected_apart w s K m arrays v ->
  shadow_rules w s K m arrays v -> object_region b (m_regions m) = Some obj ->
  r_end obj = addr b -> shadow_ref K m arrays v (addr b) (object_cap b (ro b)) ->
  header_at (set_reg S64 RCX (addr b) v) (addr b) obj (ro b) -> r_life obj = Freed ->
  let J := grow K b in J b /\ handles J k i /\ handle_header v k (addr i) /\
    (addr b <= addr i-16 \/ addr i <= addr b-16).
Proof.
  intros K Held Slot Heap Apart Rules Found End Ref Header Dead J.
  assert (Keep : handles J k i) by (split; [exact Held|now left]).
  assert (B : J b) by now right.
  pose proof (grown_heap w s K m ro arrays v b obj Heap Apart Rules Found End Ref Header Dead
    v eq_refl (fun _ _ => conj eq_refl eq_refl)) as G.
  split; [exact B|]. split; [exact Keep|]. split; [exact (special_headers _ _ _ _ _ G k i Keep)|].
  assert (First : handle_word J (addr i-16)) by (exists k,i; split; [exact Keep|lia]).
  assert (Last : handle_word J (addr i-1)) by (exists k,i; split; [exact Keep|lia]).
  pose proof (special_space _ _ _ _ _ G _ First b obj B Found) as [Lo _].
  pose proof (special_space _ _ _ _ _ G _ Last b obj B Found) as [Hi _].
  lia.
Qed.
