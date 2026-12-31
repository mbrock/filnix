(** A packet starts the IR with converted parameters and the original
    [[snapshot]]. The packet-indexed handler will need the corresponding
    IR execution at return. No top-level theorem uses this proof yet. *)
From Stdlib Require Import List Relations ZArith Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Semantics Validate Machine
  Dominance Walk Steps Invariant Single ExternalMachine.
From Backend Require Import Abi Regs Amd64StaticUsesLines Located LocatedAllocation LocatedLive LocatedNeed
  LocatedSharedCaps SelectTerms OpenIR OpenLocated.
From Backend Require SelectLiveness.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation validated md := (Validate.valid md = Some true).
Local Definition layout_of md := allocated_layout (Abi.module_symbols md).

(** A packet frame starts the same instruction history as an ordinary entry. *)
Lemma packet_history E md ge f xs fr m fuel c : validated md -> plain_module md -> ge_module ge = md ->
  In (IFunc f) md -> packet_frame f xs = Some fr -> open_reachable E ge (mkConfig fr [] m fuel) c ->
  tracked md c.
Proof.
  intros V Plain G M Frame Run.
  assert (Start : tracked md (mkConfig fr [] m fuel))
    by (split; [constructor|exact (entry_history _ _ xs _ V Plain M Frame)]).
  clear Frame. induction Run; eauto using open_track.
Qed.

(** Each step on the allocated homes has a matching IR execution from the packet frame. *)
Lemma packet_run E md : validated md -> plain_module md -> no_dropped_reads md ->
  forall ge f xs m fuel fr st, ge_module ge = md -> In (IFunc f) md ->
  packet_frame f xs = Some fr -> loaded (lo_place (layout_of md) f) (fr_env fr) st -> forall l, open_lreachable E ge (layout_of md) (mkLConfig (placed fr st) [] m fuel) l ->
  exists c, open_reachable E ge (mkConfig fr [] m fuel) c /\ invariant needed (layout_of md) md c l /\ snapshot_agrees (layout_of md) c l.
Proof.
  intros V Plain Reads ge f xs m fuel fr st <- M Frame Load l Path.
  pose proof (SelectLiveness.needed_layout _ V Plain Reads) as Layout.
  set (start := mkConfig fr [] m fuel).
  assert (Run : forall a b, open_lreachable E ge (layout_of (ge_module ge)) a b ->
    forall c, open_reachable E ge start c -> invariant needed (layout_of (ge_module ge)) (ge_module ge) c a ->
    snapshot_agrees (layout_of (ge_module ge)) c a -> exists d, open_reachable E ge start d /\
      invariant needed (layout_of (ge_module ge)) (ge_module ge) d b /\ snapshot_agrees (layout_of (ge_module ge)) d b).
  { intros a b H. induction H; intros c Steps Inv Cut.
    - destruct (simulate_cut _ _ _ _ _ V Plain Reads
        (packet_history _ _ _ _ _ _ _ _ _ V Plain eq_refl M Frame Steps) Inv H) as (d & S & I).
      exists d. split; [eapply rt_trans; [exact Steps|now apply rt_step]|exact I].
    - eauto.
    - destruct (IHclos_refl_trans1 _ Steps Inv Cut) as (d & S & I & C). exact (IHclos_refl_trans2 _ S I C). }
  exact (Run _ _ Path _ (rt_refl _ _ _) (initial needed _ _ _ xs _ _ [] [] m fuel Layout V M Frame Load
    (empty_stack _ _)) (packet_cut _ _ xs _ _ _ _ _ _ Frame)).
Qed.
