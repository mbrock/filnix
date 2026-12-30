(** A caller can use a local object again after a library call. The
    caller needs the same bytes and [[capability|capabilities]], and
    it needs to know that no other object now shares those bytes. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics Identity ExternalCalls.
From Backend Require Import SelectTerms OpenIR SelectLocalFrame SelectRuntime.
From Backend Require Import InitialCaps.
Import ListNotations.
Local Open Scope Z_scope.

Theorem library_object ge site xs m o t b e : sources_ok ge xs m -> regions_ok m ->
  object_region b (m_regions m) = Some (mkRegion b e Stack Live) ->
  (forall x, addr b <= x < e -> exclusive m b x) -> E_safe ge site xs m o t ->
  object_region b (m_regions t) = Some (mkRegion b e Stack Live) /\
  forall x, addr b <= x < e -> exclusive t b x /\ m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x.
Proof.
  intros Good Ok At Own Effect.
  destruct (E_safe_memory _ _ _ _ _ _ Effect Ok) as (_ & _ & _ & _ & Keep).
  pose proof (Keep _ _ At (or_introl eq_refl)) as After. split; [assumption|].
  intros x Bounds. split; [|exact (library_local _ _ _ _ _ _ _ _ _ Good At eq_refl eq_refl (Own x Bounds) Effect)].
  split; [exists b,(mkRegion b e Stack Live); auto|].
  destruct Effect as (born & extended & src & wr & rel & ys & Grow & _ & _ & (_ & Rows & _) & _).
  destruct (grow_other _ _ _ _ _ _ Grow At eq_refl eq_refl (Own x Bounds)) as (_ & Still & _).
  intros i r F Range. destruct (Rows _ _ F) as (s & Was & [->|(_ & _ & _ & ->)]).
  - exact (proj2 Still _ _ Was Range).
  - cbn [r_end] in Range. lia.
Qed.
