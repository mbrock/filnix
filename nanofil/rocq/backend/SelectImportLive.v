(** An imported function can change the heap and overwrite scratch
    registers. The caller must still find each pointer it needs after
    the call, including the pointer's [[capability]]. *)

From Stdlib Require Import List Relations ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Abi Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage
  LocatedSlots LocatedSharedCaps Gimso SelectRep SelectDriver SelectLiveness OpenIR OpenLocated OpenReplay.
Import ListNotations.

Theorem import_pointer E w md ge c l next site :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> open_reached E md ge c l -> external_site ge (config_of lo l) site ->
  open_lstep E ge lo l next -> lf_fn last = f /\
  forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V Plain Reads Env Ready Reach Site Step. subst last f fr lo.
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & History & _).
  destruct Env as [G _]. subst md.
  destruct (open_simulate _ _ _ _ _ V Plain Reads History Inv Step) as (d & Move & After).
  assert (Source : external_site ge state site) by (destruct Inv; exact Site).
  destruct Move as [state d Core|state other xs o m' e Other Args Effect Bind].
  { pose proof (external_site_stuck _ _ _ Source). destruct Core; congruence. }
  destruct Source as (_ & At & _). destruct Other as [(_ & Eq & _)|(_ & q & b & Eq & _)]; rewrite At in Eq.
  2: discriminate.
  injection Eq as Label Result Name Args' Rest Jump.
  destruct Inv as [g old st ls why pt cs ds m fuel D M Stack R Cov A].
  cbn [fr_at c_frame] in At. subst pt.
  unfold resume_external in After. cbn [c_frame fr_fn fr_locals c_callers c_fuel] in After.
  inversion After as [g' old' st' ls' why' pt' cs' ds' m0 fuel0 D' M' Stack' R' Cov' B]; subst.
  cbn [lc_frame lf_at lf_fn lf_store c_frame fr_env] in *. split; [reflexivity|].
  intros n Live Class Old. rewrite Result in Old. rewrite Label,Result,Name,Args',Rest,Jump in R,A |- *.
  assert (Prev : needed g (Exec (site_label other)
    (Call (site_result other) (Global (site_name other)) (site_args other) :: site_rest other) (site_jump other)) n).
  { eapply carry; [exact R|apply instr|exact Live|now rewrite call_defs]. }
  split; [exact Prev|].
  rewrite <- (pointer_view _ _ st' n V M Class), <- (pointer_view _ _ st n V M Class).
  exact (eq_trans (eq_sym (B n (conj (needed_ready _ _ _ _ V M (Plain g M) Live _ R') Live)))
    (eq_trans (returned_env_other _ _ _ _ _ Bind Old)
      (A n (conj (needed_ready _ _ _ _ V M (Plain g M) Prev _ R) Prev)))).
Qed.
