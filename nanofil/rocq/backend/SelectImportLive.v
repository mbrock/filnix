(** An imported function can change the heap and overwrite scratch
    registers. The caller must still find each pointer it needs after
    the call, including the pointer's [[capability]]. *)

From Stdlib Require Import String List Relations ZArith.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Machine Steps Dominance Single ExternalMachine.
From Backend Require Import Abi Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage
  LocatedSlots LocatedSharedCaps Gimso SelectRep SelectDriver SelectLiveness OpenIR OpenLocated OpenReplay.
Import ListNotations.

Lemma open_stuck ge state site : open_site ge state site -> Semantics.step ge state = Stuck "instruction"%string.
Proof.
  intros [Direct|(D & q & b & At & Value & _ & Check & Find & NotFree)].
  - exact (external_site_stuck _ _ _ Direct).
  - unfold Semantics.step. rewrite At,D. unfold inst_step. rewrite Value.
    destruct (map_option (arg_x ge (fr_env (c_frame state))) (site_args site)); [|reflexivity].
    cbn -[function_check_res find_fn is_free_name]. rewrite Check.
    cbn -[find_fn is_free_name]. now rewrite Find,NotFree.
Qed.

Lemma source_site ge md state l site : validated md -> plain_module md -> no_dropped_reads md ->
  invariant needed (layout_of md) md state l -> open_site ge (config_of (layout_of md) l) site -> open_site ge state site.
Proof.
  intros V Plain Reads Inv [Direct|(Doom & q & b & At & Target & Rest)].
  - left. destruct Inv. exact Direct.
  - right. destruct Inv as [g e st ls why pt cs ds m fuel D M Stack R Cov A].
    split; [exact Doom|]. exists q,b. split; [exact At|]. split; [|exact Rest].
    pose proof (SelectLiveness.needed_layout md V Plain Reads) as Layout.
    assert (Read : agree (fun n => In n (next_uses pt)) e (view (lo_place (layout_of md) g) st)).
    { intros n U. apply A. split; [exact (operands _ _ _ _ V M R n U)|exact (proj1 (reads _ _ _ Layout _ _ _ M R) n U)]. }
    cbn [config_of frame_of lc_frame lf_at c_frame fr_at] in At. rewrite At in Read.
    cbn [c_frame fr_env]. rewrite (values ge e _ (Tmp q :: map Validate.arg_value (site_args site)) Read (Tmp q) (or_introl eq_refl) F).
    exact Target.
Qed.

Theorem import_pointer E w md ge c l next site :
  let lo := layout_of md in let fr := lc_frame l in let f := lf_fn fr in let last := lc_frame next in
  validated md -> plain_module md -> no_dropped_reads md -> program_environment md ge ->
  SelectRuntime.ready w md c -> open_reached E md ge c l -> open_site ge (config_of lo l) site ->
  open_lstep E ge lo l next -> lf_fn last = f /\
  forall n, needed f (lf_at last) n -> In (n,P) (function_temps f) ->
    ~ In n (result_names (site_result site)) -> needed f (lf_at fr) n /\
    read_temp (lo_place lo f) (lf_store last) n P = read_temp (lo_place lo f) (lf_store fr) n P.
Proof.
  intros lo fr f last V Plain Reads Env Ready Reach Site Step. subst last f fr lo.
  destruct (open_reached_live _ _ _ _ _ _ V Plain Reads Env Ready Reach) as (state & Inv & History & _).
  destruct Env as [G _]. subst md.
  destruct (open_simulate _ _ _ _ _ V Plain Reads History Inv Step) as (d & Move & After).
  pose proof (source_site _ _ _ _ _ V Plain Reads Inv Site) as Source.
  destruct Move as [state d Core|state other xs o m' e Other Args Effect Bind].
  { pose proof (open_stuck _ _ _ Source). destruct Core; congruence. }
  destruct (site_instruction _ _ _ Source) as (_ & i & At & Kind).
  destruct (site_instruction _ _ _ Other) as (_ & j & Eq & _). rewrite At in Eq.
  injection Eq as Label Ins Rest Jump. subst j.
  assert (Defs : map fst (Validate.inst_temp_defs i) = result_names (site_result site))
    by (destruct Kind as [->|[q ->]]; [apply call_defs|apply raw_call_defs]).
  assert (Result : result_names (site_result site) = result_names (site_result other)).
  { rewrite <- Defs. destruct Other as [(_ & Eq' & _)|(_ & q & b & Eq' & _)]; rewrite At in Eq';
      injection Eq' as _ -> _ _; [apply call_defs|apply raw_call_defs]. }
  destruct Inv as [g old st ls why pt cs ds m fuel D M Stack R Cov A].
  cbn [fr_at c_frame] in At. subst pt.
  unfold resume_external in After. cbn [c_frame fr_fn fr_locals c_callers c_fuel] in After.
  inversion After as [g' old' st' ls' why' pt' cs' ds' m0 fuel0 D' M' Stack' R' Cov' B]; subst.
  cbn [lc_frame lf_at lf_fn lf_store c_frame fr_env] in *. split; [reflexivity|].
  intros n Live Class Old. rewrite Label,Rest,Jump in R,A |- *.
  assert (Prev : needed g (Exec (site_label other)
    (i :: site_rest other) (site_jump other)) n).
  { eapply carry; [exact R|apply instr|exact Live|now rewrite Defs]. }
  split; [exact Prev|]. rewrite Result in Old.
  rewrite <- (pointer_view _ _ st' n V M Class), <- (pointer_view _ _ st n V M Class).
  exact (eq_trans (eq_sym (B n (conj (needed_ready _ _ _ _ V M (Plain g M) Live _ R') Live)))
    (eq_trans (returned_env_other _ _ _ _ _ Bind Old)
      (A n (conj (needed_ready _ _ _ _ V M (Plain g M) Prev _ R) Prev)))).
Qed.
