(** A service may release a heap object without calling a named function.
    The successful [free_res] supplies both the caller's reservation and
    the operation that the allocation history records. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax Values Memory Runtime Semantics Machine Identity.
From Backend Require Import Located SelectTerms SelectDriver OpaqueService.
From Backend Require SelectBank SelectInv ServiceLink ServiceReplay History ExitHistory.
From Backend Require ServiceBoundary.
From Backend Require ServiceCut.
Import ListNotations.

Lemma receipt w E m t p : free_res p m = Some (ok,t) ->
  History.paid w m t /\ ExitHistory.trace w E m t.
Proof.
  intro Free. split; [|exact (ExitHistory.freed w E m m p t (ExitHistory.begin w E m) Free)].
  pose proof (free_res_lifetime _ _ _ _ Free) as Life.
  split; [apply lifetime_ids_persists; [exact Life|]|intros c ls _ Bank; exact (SelectBank.free_spare _ _ _ _ _ Bank Life)].
  intros b r At. pose proof (free_res_keeps_ids _ _ _ _ Free b ltac:(congruence)).
  destruct (object_region b (m_regions t)); [eauto|contradiction].
Qed.

Theorem released extra svc L w start md ge c l next x p :
  let E := ServiceBoundary.effect extra svc L in
  let R := ServiceLink.linked extra svc L in
  SelectInv.program_ok md ge -> In (IFunc (call_function c)) md ->
  ServiceReplay.replay extra svc R md ge c l -> ExitHistory.trace w E start (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some x) l next ->
  free_res p (lc_mem l) = Some (ok,after x) ->
  ServiceReplay.replay extra svc R md ge c next /\ ExitHistory.trace w E start (lc_mem next) /\
  exists ir e, c_mem ir = lc_mem l /\ returns extra svc ge ir x e /\
    ServiceLink.edge extra svc R ge [(ge,lc_mem l,x)] ir (resume_ir ir x e).
Proof.
  intros E R P M Old Prior Step Free.
  destruct (receipt w E _ _ _ Free) as [Paid Segment].
  exact (ServiceCut.recorded extra svc L _ _ _ _ _ _ _ _ P M Old Prior Step Paid Segment).
Qed.
