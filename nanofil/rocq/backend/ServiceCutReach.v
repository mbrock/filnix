(** A service step extends the path stored at the machine cut. The
    history must cover the memory returned by that very step. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Amd64File Amd64AuditCompiler Located LocatedTyped SelectTerms SelectDriver OpaqueService.
From Backend Require ServiceLink ServiceReplay ExitHistory SelectInv.
From Backend Require ServiceReach ServiceTyped SelectTyped.
From Backend Require ServiceBoundary.
From Backend Require ServiceCut ServiceFree.
Import ListNotations.

Lemma transition extra svc L md ge w c l next x :
  let E := ServiceBoundary.effect extra svc L in
  let R := ServiceLink.linked extra svc L in
  SelectInv.program_ok md ge -> SelectTyped.inputs_ok md c ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c l ->
  ServiceReplay.replay extra svc R md ge c l ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some x) l next ->
  (m_regions (after x) = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,after x)) ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c next /\
  located_operands (layout_of md) next /\ ServiceReplay.replay extra svc R md ge c next /\
  ExitHistory.trace w E (call_memory c) (lc_mem next) /\
  exists ir e, c_mem ir = lc_mem l /\ returns extra svc ge ir x e /\
    ServiceLink.edge extra svc R ge [(ge,lc_mem l,x)] ir (resume_ir ir x e).
Proof.
  intros E R P Input Path Old Prior Step Op.
  assert (Next : ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c next).
  { destruct Path as (fuel & init & first & Neg & Start & Run).
    exists fuel,init,first. split; [exact Neg|]. split; [exact Start|].
    eapply rt_trans; [exact Run|]. apply rt_step. now exists (Some x). }
  split; [exact Next|]. split.
  - exact (proj1 (ServiceTyped.operands extra svc _ (ServiceTyped.checked_boundary extra svc L) md ge c next P Input Next)).
  - pose proof (proj1 Input) as M.
    destruct Op as [Same|[p Free]].
    + exact (ServiceCut.bytes extra svc L _ _ _ _ _ _ _ _ P M Old Prior Step Same).
    + exact (ServiceFree.released extra svc L _ _ _ _ _ _ _ _ p P M Old Prior Step Free).
Qed.

Lemma advance extra svc L md ge w os {rt} (a : addresses rt (output_lines os)) locals sites skip c l pc u next x :
  let E := ServiceBoundary.effect extra svc L in
  let R := ServiceLink.linked extra svc L in
  ServiceReach.cut extra svc L md ge w os a locals sites skip c l pc u ->
  ExitHistory.trace w E (call_memory c) (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some x) l next ->
  (m_regions (after x) = m_regions (lc_mem l) \/ exists p, free_res p (lc_mem l) = Some (ok,after x)) ->
  ServiceTyped.reached extra svc (ServiceTyped.checked extra svc L) md ge c next /\
  located_operands (layout_of md) next /\ ServiceReplay.replay extra svc R md ge c next /\
  ExitHistory.trace w E (call_memory c) (lc_mem next) /\
  exists ir e, c_mem ir = lc_mem l /\ returns extra svc ge ir x e /\
    ServiceLink.edge extra svc R ge [(ge,lc_mem l,x)] ir (resume_ir ir x e).
Proof.
  intros E R [Ready _ _ Path Old _ _ _ P _ _].
  exact (transition extra svc L md ge w c l next x P (SelectTyped.fixed_inputs w md c (proj1 P) Ready) Path Old).
Qed.
