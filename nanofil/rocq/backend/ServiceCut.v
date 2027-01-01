(** The caller pays for the memory that the service actually returns.
    The event names the input memory after register losses and the reply
    that resumes the caller. Resolving the helper supplies neither fact. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime Machine Identity.
From Backend Require Import Located LocatedAllocation LocatedNeed Gimso SelectTerms SelectLiveness
  SelectDriver OpenLocated OpaqueService.
From Backend Require ServiceLink ServiceReplay SelectRuntime SelectReleaseLocals
  ExitHistory History Ledger.
From Backend Require ServiceBoundary.
Import ListNotations.

Section Cut.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : LinkedIR.links.
Local Abbreviation R := (ServiceLink.linked extra svc L).
Local Abbreviation E := (ServiceBoundary.effect extra svc L).
Local Abbreviation replay := (ServiceReplay.replay extra svc R).
Local Abbreviation checked md ge := (validated md /\ plain_module md /\ no_dropped_reads md /\ program_environment md ge).

(** A local instruction changes no region. A return may instead empty
    the regions of the locals that the callee releases. *)
Lemma replay_one md ge c l next : checked md ge -> In (IFunc (call_function c)) md ->
  replay md ge c l -> lstep ge (layout_of md) l next ->
  m_regions (lc_mem next) = m_regions (lc_mem l) -> replay md ge c next.
Proof.
  intros (V & Plain & Reads & Env) M Old Step Same.
  refine (ServiceReplay.plain _ _ _ _ _ _ _ _ V Plain Reads Env M Old
    (located_core _ _ _ _ _ Step) (persists_same _ _ Same) _ _); rewrite Same; [exact (proj1 Old)|exact (proj1 (proj2 Old))].
Qed.

Lemma replay_pop md ge c l next K locals : checked md ge -> In (IFunc (call_function c)) md ->
  replay md ge c l -> lstep ge (layout_of md) l next -> invalidate_locals locals (lc_mem l) = Some (lc_mem next) ->
  SelectReleaseLocals.released_locals K (lc_mem l) (lc_mem next) -> replay md ge c next.
Proof.
  intros (V & Plain & Reads & Env) M Old Step Pop Gone.
  refine (ServiceReplay.plain _ _ _ _ _ _ _ _ V Plain Reads Env M Old (located_core _ _ _ _ _ Step) _ _ _).
  - exact (region_ids_persists _ _ (proj1 (invalidate_locals_kept _ _ _ Pop)) (invalidate_locals_ids _ _ _ Pop)).
  - exact (SelectReleaseLocals.fit_after _ _ _ Gone (proj1 Old)).
  - intros i r Found. destruct (proj1 (invalidate_locals_kept _ _ _ Pop) _ _ Found) as (o & Was & [->|[_ ->]]);
      [exact (proj1 (proj2 Old) _ _ Was)|reflexivity].
Qed.

Lemma replay_local md ge c l next results : checked md ge -> In (IFunc (call_function c)) md ->
  replay md ge c l -> local_path ge (layout_of md) results l next -> replay md ge c next.
Proof.
  intros Program M Old Path. revert Old.
  induction Path as [x y (Step & _ & Same & _)|x|x y z _ A _ B]; auto.
  intro Old. exact (replay_one _ _ _ _ _ Program M Old Step Same).
Qed.

(** The account can advance for any paid service. An allocation history
    records more: it identifies the actual grants and releases. *)
Theorem paid_event w start md ge c l next x : checked md ge -> In (IFunc (call_function c)) md ->
  replay md ge c l -> ExitHistory.trace w E start (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some x) l next -> History.paid w (lc_mem l) (after x) ->
  replay md ge c next /\ lc_mem next = after x /\ Ledger.account w start (lc_mem next) /\
  exists ir e, c_mem ir = lc_mem l /\ returns extra svc ge ir x e /\
    ServiceLink.edge extra svc R ge [(ge,lc_mem l,x)] ir (resume_ir ir x e).
Proof.
  intros (V & Plain & Reads & Env) M Old Trace Step Paid.
  split; [exact (ServiceReplay.imported _ _ _ _ _ _ _ _ _ V Plain Reads Env M Old Step)|].
  destruct Step as (s & during & out & e & _ & Reply & _ & _ & ->).
  pose (ir := config_of (layout_of md) (mkLConfig (with_store (lc_frame l) s) (lc_callers l) (lc_mem l) (lc_fuel l))).
  destruct (ServiceBoundary.service_account extra svc w start ge ir x e (ExitHistory.account _ _ _ _ Trace) Reply Paid)
    as [Edge Account].
  split; [reflexivity|]. split; [exact Account|]. exists ir,e. split; [reflexivity|exact (conj Reply (Edge R))].
Qed.

Lemma append w start m t : ExitHistory.trace w E start m -> ExitHistory.trace w E m t ->
  ExitHistory.trace w E start t.
Proof.
  intros Prior Segment. induction Segment; [exact Prior| | | | | | |].
  - eapply ExitHistory.same; eassumption.
  - eapply ExitHistory.local; eassumption.
  - eapply ExitHistory.grant; eassumption.
  - eapply ExitHistory.freed; eassumption.
  - eapply ExitHistory.popped; eassumption.
  - eapply ExitHistory.returned; eassumption.
  - eapply ExitHistory.copied; eassumption.
Qed.

Theorem recorded w start md ge c l next x : checked md ge -> In (IFunc (call_function c)) md ->
  replay md ge c l -> ExitHistory.trace w E start (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some x) l next -> History.paid w (lc_mem l) (after x) ->
  ExitHistory.trace w E (lc_mem l) (after x) ->
  replay md ge c next /\ ExitHistory.trace w E start (lc_mem next) /\
  exists ir e, c_mem ir = lc_mem l /\ returns extra svc ge ir x e /\
    ServiceLink.edge extra svc R ge [(ge,lc_mem l,x)] ir (resume_ir ir x e).
Proof.
  intros P M Old Prior Step Paid Segment.
  destruct (paid_event _ _ _ _ _ _ _ _ P M Old Prior Step Paid) as (New & End & _ & Edge).
  split; [exact New|]. split; [rewrite End; exact (append _ _ _ _ Prior Segment)|exact Edge].
Qed.

(** A byte write leaves the region table alone. The caller can therefore
    pay for this reply without asking the allocator for a receipt. *)
Corollary bytes w start md ge c l next x : checked md ge -> In (IFunc (call_function c)) md ->
  replay md ge c l -> ExitHistory.trace w E start (lc_mem l) ->
  lstep_with extra E svc ge (layout_of md) (Some x) l next ->
  m_regions (after x) = m_regions (lc_mem l) ->
  replay md ge c next /\ ExitHistory.trace w E start (lc_mem next) /\
  exists ir e, c_mem ir = lc_mem l /\ returns extra svc ge ir x e /\
    ServiceLink.edge extra svc R ge [(ge,lc_mem l,x)] ir (resume_ir ir x e).
Proof.
  intros P M Old Prior Step Same.
  refine (recorded _ _ _ _ _ _ _ _ P M Old Prior Step (History.same _ _ _ Same) _).
  eapply ExitHistory.same; [apply ExitHistory.begin|exact Same].
Qed.
End Cut.
