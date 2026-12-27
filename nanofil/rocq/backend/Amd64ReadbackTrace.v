(** We project a machine trace onto the accesses it makes
    to objects. A normal return must show exactly one
    eight-byte store followed by one byte load. We recover
    both addresses from the machine.

    An attempted access may fault and never enter a trace.
    We also account for the prefix that ends immediately
    before each attempt. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Memory.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Procedure Amd64LoopAttempt Amd64AuditWorld Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditDecode Amd64AuditRegisters Amd64AuditEffect
  Amd64AuditPermit Amd64AuditAccess Amd64AuditCheck Amd64Location Amd64Readback
  Amd64ReadbackCheck Amd64ReadbackStep Amd64ReadbackRun Amd64AuditRun
  Amd64AuditABIRun Amd64AuditLast Amd64ProcedureLoop Amd64AuditArea
  Amd64AuditControl Amd64AuditDecodeProof Amd64Observation Amd64LoopTrace Amd64ProcedureFlow.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Inductive payload_event :=
| Access (address width : Z) (need : rights).

Definition payload_events op v :=
  match touches op with
  | Operand addr width need =>
      if is_payload addr then [Access (effective_address addr v) width need] else []
  | _ => []
  end.

Definition observe_payload code pc v :=
  match nth_error code pc with
  | Some l =>
      match audit_decode l with
      | Some op => payload_events op v
      | None => []
      end
  | None => []
  end.

Definition payload_trace code s tr := projected (observe_payload code) s tr.

Definition store_event q w := Access (rb_base q w) 8 Write.
Definition load_event q w := Access (rb_base q w + rb_offset q) 1 Read.

Definition phase_events q w stage :=
  match stage with
  | Waiting | Prepared _ => []
  | Written => [store_event q w]
  | Selected _ | Returning => [store_event q w; load_event q w]
  end.

Definition rb_history q w (phases : list (option phase)) (_ pc : nat) (_ : machine) :=
  match nth_error phases pc with
  | Some (Some stage) => phase_events q w stage
  | _ => []
  end.

Definition rb_exit a q w value why (events : list payload_event) :=
  exists stage t, phase_holds a q w value stage t /\
    events = phase_events q w stage /\
    forall target, why = Returned target -> stage = Returning.

(** ## Adding the current event

    A move or a label leaves the projected history alone.
    The two payload operations must add their own events
    at the transition required by the certificate. *)

Lemma auxiliary_silent op v :
  auxiliary op = true -> payload_events op v = [].
Proof.
  intro OK. unfold payload_events.
  destruct (touches op) as [|addr n need| | |] eqn:Touch; try reflexivity.
  pose proof (auxiliary_apart _ _ _ _ OK Touch) as Apart.
  unfold is_payload. destruct (area_of addr); congruence.
Qed.

Lemma readback_event q w value v pre op post :
  readback_row q w value v pre op post ->
  phase_events q w pre ++ payload_events op v = phase_events q w post.
Proof.
  intro Row. destruct Row as [op OK |i r Word|i addr Word Area At|r addr Area At|
    op OK Keep|addr r Area At|src dst| | | ]; try reflexivity.
  all: try solve [rewrite (auxiliary_silent _ _ OK); reflexivity].
  all: unfold payload_events; cbn [touches ordinary_footprint]; unfold is_payload;
    rewrite Area, At; reflexivity.
Qed.

Lemma readback_edge phases post pc :
  checked_edge phase_eqb phases post (Some pc) = true ->
  nth_error phases pc = Some (Some post).
Proof.
  intro Edge. destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & Same).
  apply phase_eqb_eq in Same as ->. exact Slot.
Qed.

Lemma rb_empty code entry q w table phases s :
  check_control code entry Waiting phase_eqb (readback_transfer q table) phases = true ->
  empty_history (rb_history q w phases) entry code s.
Proof.
  unfold check_control. rewrite !andb_true_iff. intros [[_ Edge] _] start Entry.
  rewrite Entry in Edge. unfold rb_history. now rewrite (readback_edge _ _ _ Edge).
Qed.

Lemma rb_steps a code entry q value table phases w rt hs :
  procedure_abi a code entry -> location_table a code entry table ->
  well_placed a w -> poll_contract a w rt ->
  0 <= rb_offset q < 8 -> readback_word q code = Some value ->
  check_control code entry Waiting phase_eqb (readback_transfer q table) phases = true ->
  history_step (observe_payload code) (rb_history q w phases) (rb_exit a q w value)
    rt hs entry code (initial w).
Proof.
  intros Safe Rows Layout Poll Range Word Check tick pc v Seen.
  pose proof (readback_edges a code entry w rt hs q value table Safe Rows Layout Poll Range Word)
    as Edges.
  destruct (control_sound rt hs entry code (initial w) Waiting phase_eqb
    (readback_transfer q table) phases (phase_holds a q w value)
    Check I (phase_weaker a q w value) Edges tick pc v Seen)
    as (pre & Slot & Known & Line).
  split.
  - intros name Here.
    pose proof (certified_label _ _ _ _ _ _ _ Line Here) as Edge.
    unfold rb_history. now rewrite Slot, (readback_edge _ _ _ Edge).
  - intros name suffix args act t Here Step.
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line Here)
      as (op & post & Decode & Transfer & Targets).
    destruct (readback_at a code entry w rt hs q value table tick pc v pre _ op post
      Safe Rows Layout Poll Range Word Seen Here Decode Known Transfer) as [Row Next].
    rewrite (audit_decode_sound rt _ _ _ _ Decode) in Step.
    unfold rb_history, observe_payload. rewrite Slot, Here, Decode.
    rewrite (readback_event _ _ _ _ _ _ _ Row).
    destruct act as [dst|why].
    + intros next Dest.
      specialize (Targets dst (continues_to _ _ _ _ _ _ Step)).
      rewrite Dest in Targets. now rewrite (readback_edge _ _ _ Targets).
    + exists post,t. split; [exact (Next _ _ Step)|]. split; [reflexivity|].
      intros target StopAt. subst why. destruct (audit_ret _ _ _ _ _ _ Step) as [-> _].
      exact (readback_return _ _ _ _ _ _ Row).
Qed.

(** ## The observable result

    Every completed return shows the same two operations
    in the same order. For an arbitrary visit, we recover
    its projected prefix even if the run never returns. *)

Lemma readback_controls a code entry cx q value table phases w rt hs :
  check_readback a code entry cx q value table phases = true ->
  well_placed a w -> poll_contract a w rt ->
  empty_history (rb_history q w phases) entry code (initial w) /\
  history_step (observe_payload code) (rb_history q w phases) (rb_exit a q w value)
    rt hs entry code (initial w).
Proof.
  intros Checked Layout Poll.
  unfold check_readback in Checked.
  rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in Checked.
  destruct (readback_word _ _) as [actual|] eqn:Word; [|destruct Checked; discriminate].
  rewrite andb_true_iff, Z.eqb_eq in Checked.
  destruct Checked as [[ABI Range] [-> History]].
  split; [exact (rb_empty _ _ _ _ _ _ _ History)|].
  exact (rb_steps _ _ _ _ _ _ _ _ _ _ (abi_table_sound _ _ _ _ _ ABI)
    (abi_location_table _ _ _ _ _ ABI) Layout Poll Range Word History).
Qed.

Theorem readback_trace a code entry cx q value table phases w rt hs fuel target t trace :
  check_readback a code entry cx q value table phases = true ->
  well_placed a w -> poll_contract a w rt ->
  run_loop fuel rt hs entry code (initial w) = Some (Returned target,t,trace) ->
  payload_trace code (initial w) trace = [store_event q w; load_event q w].
Proof.
  intros Checked Layout Poll Run.
  destruct (readback_controls _ _ _ _ _ _ _ _ _ _ hs Checked Layout Poll) as [Empty Steps].
  destruct (project_run _ _ _ _ _ _ _ _ _ _ _ _ Empty Steps Run)
    as (stage & last & _ & Events & Final).
  rewrite (Final target eq_refl) in Events. exact Events.
Qed.

Definition prefix_at rt hs entry code s tick pc v tr :=
  List.length tr = tick /\ state_after s tr = v /\
    forall rest, observes rt hs code tick pc v rest ->
      loop_trace rt hs entry code s (tr ++ rest).

Theorem readback_prefix a code entry cx q value table phases w rt hs tick pc v :
  check_readback a code entry cx q value table phases = true ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  exists tr, prefix_at rt hs entry code (initial w) tick pc v tr /\
    payload_trace code (initial w) tr = rb_history q w phases tick pc v.
Proof.
  intros Checked Layout Poll Seen.
  destruct (readback_controls _ _ _ _ _ _ _ _ _ _ hs Checked Layout Poll) as [Empty Steps].
  destruct (project_arrival _ _ _ _ _ _ _ _ _ _ _ Empty Steps Seen)
    as (tr & Len & State & Project & More).
  exists tr. exact (conj (conj Len (conj State More)) Project).
Qed.

Theorem readback_order a code entry cx q value table phases w rt hs tick pc v
    name suffix args op addr width need :
  check_readback a code entry cx q value table phases = true ->
  well_placed a w -> poll_contract a w rt ->
  arrives rt hs entry code (initial w) tick pc v ->
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  touches op = Operand addr width need -> area_of addr = Payload ->
  exists tr, prefix_at rt hs entry code (initial w) tick pc v tr /\
    payload_trace code (initial w) tr = match need with
       | Write => []
       | Read => [store_event q w]
       end.
Proof.
  intros Checked Layout Poll Seen At Decode Touch Area.
  destruct (readback_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Layout Poll Seen)
    as (tr & Path & Project).
  exists tr. split; [exact Path|].
  destruct (readback_sound _ _ _ _ _ _ _ _ Checked) as [Safe Spec].
  unfold check_readback in Checked.
  rewrite !andb_true_iff, Z.leb_le, Z.ltb_lt in Checked.
  destruct (readback_word _ _) as [actual|] eqn:Word; [|destruct Checked; discriminate].
  rewrite andb_true_iff, Z.eqb_eq in Checked.
  destruct Checked as [[ABI Range] [-> History]].
  pose proof (abi_location_table _ _ _ _ _ ABI) as Rows.
  pose proof (readback_edges a code entry w rt hs q value table Safe Rows Layout Poll Range Word)
    as Edges.
  destruct (control_instruction rt hs entry code (initial w) Waiting phase_eqb
    (readback_transfer q table) phases (phase_holds a q w value)
    History I (phase_weaker a q w value) Edges tick pc v name suffix args Seen At)
    as (pre & found & post & Slot & Known & Got & Transfer & _).
  rewrite Decode in Got. injection Got as <-.
  destruct (readback_at a code entry w rt hs q value table tick pc v pre _ op post
    Safe Rows Layout Poll Range Word Seen At Decode Known Transfer) as [Row _].
  pose proof (readback_before _ _ _ _ _ _ _ _ Range Row Known) as Before.
  unfold readback_attempt in Before. rewrite Touch in Before. specialize (Before Area).
  rewrite Project. unfold rb_history. rewrite Slot.
  destruct need.
  - destruct Before as [-> _]. reflexivity.
  - destruct Before as [[->|[r ->]] _]; reflexivity.
Qed.
