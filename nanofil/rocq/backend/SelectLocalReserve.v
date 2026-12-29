(** The allocator cannot consume the space that the caller reserved
    for locals. We prove this by asking what the same machine call
    would do if the IR had already allocated that part of the [[frame]]. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Syntax Values Memory Runtime.
From Backend Require Import Amd64Word Amd64Machine Amd64Flow SelectFootprint SelectTerms SelectRuntime SelectLocalSpace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma allocator_avoids_locals w md c rt v t m lo hi n (aligned : bool) :
  let name := if aligned then "filc_allocate_with_alignment" else "filc_allocate" in
  let q := heap_req (if aligned then reg64_at v RDX else 8) (reg64_at v RSI) in
  let base := reg64_at t RAX + 16 in
  honest w rt -> SelectRuntime.ready w md c -> local_objects (call_function c) <> [] ->
  fst (local_space w) <= lo -> snd (local_space w) = hi ->
  room (lo,hi) m n -> represents_memory w v m -> valid_call w name v ->
  call_helper rt name v = Some t -> room (lo,hi) (allocated m q base) n.
Proof.
  intros name q base H Ready Has Start End Room Hist Valid Call.
  destruct (Z_lt_dec 0 n) as [Pos|Empty].
  2: { destruct Room as (A & B & C & D & _). repeat split; try assumption; intros; lia. }
  pose proof (clean_fresh lo hi m n n Room Pos ltac:(lia)) as Fresh.
  destruct Room as (A & B & C & D & Clean).
  pose proof (local_stable _ _ _ Ready Has v m _ Hist
    (local_begin _ _ lo n Start ltac:(lia) ltac:(lia) ltac:(lia) Fresh)) as Alt.
  assert (Effect : allocation_effect w (fun _ => False) (represents_memory w) (loans w name v) aligned v t).
  { destruct aligned; [exact (aligned_ok _ _ H _ v t Valid Call)|exact (allocate_ok _ _ H _ v t Valid Call)]. }
  destruct Effect as [_ Reserve].
  destruct (Reserve _ (fun _ => false) (fun _ => 0) Alt ltac:(intros b obj Bad; contradiction)
    ltac:(constructor; intros; contradiction)) as (_ & (_ & _ & _ & Apart) & _).
  specialize (Apart (new_id m lo) (mkRegion (new_id m lo) (lo+n) Stack Live)
    ltac:(cbn [allocated m_regions object_region r_id]; now rewrite oid_eqb_refl) eq_refl).
  fold base q in Apart.
  change ((base =? lo) || ((base <? lo+n) && (lo <? base + req_extent q)) = true -> false = true)%bool in Apart.
  rewrite Bool.orb_true_iff,Bool.andb_true_iff,Z.eqb_eq,!Z.ltb_lt in Apart.
  assert (Separate : ~ (base = lo \/ base < lo+n /\ lo < base + req_extent q)) by (intro Hit; discriminate (Apart Hit)).
  assert (Extent : 0 <= req_extent q).
  { change (0 <= (get_reg S64 RSI v + 15) / 16 * 16). pose proof (get_reg_range S64 RSI v).
    apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia. }
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros x Range d r At Life. cbn [allocated m_regions object_region r_id] in At.
  destruct (oid_eqb (new_id m base) d) eqn:E.
  - apply oid_eqb_eq in E. subst d. injection At as <-.
    change (x < base \/ (base < x /\ base + req_extent q <= x)). lia.
  - rewrite lookup_retire in At. destruct (object_region d _) as [s|] eqn:F; [|discriminate]. injection At as <-.
    unfold retire in *. destruct (victim q base s); [discriminate|exact (Clean x Range d s F Life)].
Qed.
