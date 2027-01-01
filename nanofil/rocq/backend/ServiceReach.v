(** The caller needs a live IR state at the cut after a service. The
    ordinary execution cannot supply one there. The allocated service
    path supplies the state and the history for the next local step. *)
From Stdlib Require Import List Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Amd64File Amd64AuditCompiler Located LocatedAllocation LocatedNeed LocatedLive
  LocatedSharedCaps Gimso SelectTerms SelectDriver SelectLiveness SelectInv.
From Backend Require ServiceLink ServiceReplay ServiceBoundary LinkedIR OpenLocated LocatedReplay ServiceTyped LocatedTyped.

Section Cut.
Variable extra : list Values.ptr.
Variable svc : OpaqueService.service.
Variable L : LinkedIR.links.
Variable md : Syntax.module.
Variable ge : genv.
Local Abbreviation R := (ServiceLink.linked extra svc L).
Let paths := ServiceReplay.located_run extra svc R ge (layout_of md).
Definition reached := reached_by paths md.

Definition cut w os {rt} (a : addresses rt (output_lines os)) locals :=
  inv_using w md os a ge locals
    (ServiceReplay.located_run extra svc (ServiceTyped.checked extra svc L) ge (layout_of md))
    (ServiceReplay.replay extra svc R md ge).

Lemma at_cut w os {rt} (a : addresses rt (output_lines os)) locals sites skip c l pc u :
  cut w os a locals sites skip c l pc u -> reached c l /\ ServiceReplay.replay extra svc R md ge c l.
Proof.
  intro Inv. split.
  - exact (ServiceTyped.linked_reach extra svc L md ge c l (path_using w md os a ge locals _ _ sites skip c l pc u Inv)).
  - exact (replay_state_using w md os a ge locals _ _ sites skip c l pc u Inv).
Qed.

Lemma typed_cut w os {rt} (a : addresses rt (output_lines os)) locals sites skip c l pc u :
  cut w os a locals sites skip c l pc u -> LocatedTyped.located_operands (layout_of md) l.
Proof.
  intros [Ready _ _ Path _ _ _ _ Ok _ _].
  exact (ServiceTyped.typed extra svc _ (ServiceTyped.checked_boundary extra svc L) w md ge Ok c l Ready Path).
Qed.

(** The existing caller needs the same start and live-state facts.
    Only the last conjunct changes the kind of IR run it records. *)
Lemma live_member c l : program_ok md ge -> In (IFunc (call_function c)) md -> reached c l ->
  exists state, invariant needed (layout_of md) md state l /\
    (forall d, step_rel ge state d -> let fr := c_frame d in active_history md (fr_fn fr) (fr_at fr) (fr_env fr)) /\
    exists fuel init first, starts (layout_of md) (call_function c) (call_arguments c) (call_memory c) fuel init first /\
      ServiceBoundary.runs extra svc L ge init state.
Proof.
  intros (V & Plain & Reads & Env) M (fuel & init & first & _ & Start & Path).
  destruct (ServiceReplay.allocated extra svc R md V Plain Reads _ _ _ _ _ _ _ (proj1 Env) M Start l Path)
    as (state & log & Run & Track & Inv & _).
  exists state. split; [exact Inv|]. split.
  - intros d Step. exact (proj2 (track_step _ _ _ _ V Plain (proj1 Env) Step Track)).
  - exists fuel,init,first. split; [exact Start|now exists log].
Qed.
End Cut.

(** Specializing the two fields to ordinary calls recovers the old
    cut by conversion, without a new obligation at each instruction. *)
Example ordinary w md os {rt} (a : addresses rt (output_lines os)) ge locals :
  inv_with w md os a ge locals = inv_using w md os a ge locals
    (OpenLocated.open_lreachable LinkedIR.E_boundary ge (layout_of md)) (LocatedReplay.replay md ge).
Proof. reflexivity. Qed.
