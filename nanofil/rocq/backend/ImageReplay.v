(** A call through a variadic adapter starts in the public function.
    We replay the IR from that function even when the machine has
    already entered the private body. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax Memory Runtime Identity.
From Backend Require Import Located LocatedAllocation Gimso SelectDriver OpenReplay OpenLocated.
From Backend Require SelectRuntime SelectInv LocatedReplay ImageOrigin PacketRoot.

Lemma open_replay_step E w md ge c l next : validated md -> plain_module md -> no_dropped_reads md ->
  program_environment md ge -> ImageOrigin.source w md c -> open_replay E md ge c l ->
  open_lstep E ge (layout_of md) l next -> persists (lc_mem l) (lc_mem next) ->
  objects_fit (m_regions (lc_mem next)) -> freed_empty (m_regions (lc_mem next)) -> open_replay E md ge c next.
Proof.
  intros V Plain Reads Env Ready.
  assert (M : In (IFunc (call_function c)) md).
  { unfold ImageOrigin.source in Ready. destruct (PacketRoot.adapter c).
    - exact (proj1 (PacketRoot.Generic.initial_call _ _ _ Ready)).
    - exact (proj1 (proj1 (SelectRuntime.ready_at _ _ _ Ready))). }
  exact (open_replay_member E md ge c l next V Plain Reads Env M).
Qed.

(** An ordinary instruction can change bytes without changing any
    object's bounds. Its next state inherits the same memory facts. *)
Lemma replay_one w md ge c l next : SelectInv.program_ok md ge -> ImageOrigin.source w md c ->
  LocatedReplay.replay md ge c l -> lstep ge (layout_of md) l next ->
  m_regions (lc_mem next) = m_regions (lc_mem l) -> LocatedReplay.replay md ge c next.
Proof.
  intros (V & Plain & Reads & Env) Ready Old Step Same.
  eapply (open_replay_step _ _ _ _ _ _ _ V Plain Reads Env Ready Old (located_core _ _ _ _ _ Step)
    (persists_same _ _ Same)); rewrite Same; apply Old.
Qed.
