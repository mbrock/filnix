(** We prove a property at every reached instruction using
    facts only at sequence boundaries. For an interior line
    we recover a visit to the beginning and the exact steps
    from that visit. No step out of the current line is
    needed to justify its operand. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditTable Amd64SequencePath Amd64SequenceTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Recovering the invariant at an interior line

    Each verified exit has a row at its destination. The
    interior of a sequence has no such rows, so each step
    in the prefix must preserve the local invariant. *)

Lemma verified_prefix {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe less table first pre span tick u n pc v :
  check_span less table first span = true ->
  explains rt hs entry code s P Safe first pre span ->
  arrives rt hs entry code s tick first u -> P pre u ->
  prefix rt hs code first (width span) tick u n pc v ->
  Safe n pc v /\
  forall m next t, advances rt hs code n pc v m next t ->
    interior first (width span) next \/ departs P span next t.
Proof.
  intros Checked [I [Begin Step]] Seen Facts Path.
  assert (Active : I n pc v).
  { induction Path as [|n pc v m next t Earlier IH Advance Within].
    - exact (Begin _ _ Seen Facts).
    - pose proof (prefix_reached _ _ _ _ _ _ _ _ _ _ _ _ Seen Earlier) as Visit.
      destruct (proj2 (Step _ _ _ Visit IH) _ _ _ Advance)
        as [[_ Next]|[post [Target _]]]; [exact Next|].
      exfalso. exact (exit_not_interior _ _ _ _ _ _ Checked Target Within). }
  pose proof (prefix_reached _ _ _ _ _ _ _ _ _ _ _ _ Seen Path) as Visit.
  destruct (Step _ _ _ Visit Active) as [Ok Continue].
  split; [exact Ok|]. intros m next t Advance.
  destruct (Continue _ _ _ Advance) as [[Within _]|Exit]; [now left|now right].
Qed.

Definition covered {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    less (check : checker A) table n pc v :=
  exists first pre span tick u,
    nth_error table first = Some (Some pre) /\
    check first pre = Some span /\ check_span less table first span = true /\
    arrives rt hs entry code s tick first u /\ P pre u /\
    prefix rt hs code first (width span) tick u n pc v.

Definition summaries_sound {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe (check : checker A) :=
  forall first pre span, check first pre = Some span ->
    explains rt hs entry code s P Safe first pre span.

(** ## Checking all incoming edges

    A fact on entry or on departure from another sequence
    must imply the row at its destination. This comparison
    takes place again on every back edge, including a jump
    to the first line of the same sequence. *)

Lemma enter_sequence {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    start less (check : checker A) table n pc v post :
  check_sequences code entry start less check table = true ->
  (forall a b t, P a t -> less a b = true -> P b t) ->
  arrives rt hs entry code s n pc v -> P post v ->
  checked_edge less table post (Some pc) = true ->
  covered rt hs entry code s P less check table n pc v.
Proof.
  intros Checked Weaken Seen Facts Edge.
  destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & Fits).
  destruct (head_checked _ _ _ _ _ _ _ _ Checked Slot) as (span & At & Ok).
  exists pc,pre,span,n,v. split; [exact Slot|]. split; [exact At|]. split; [exact Ok|].
  split; [exact Seen|]. split; [exact (Weaken _ _ _ Facts Fits)|constructor].
Qed.

Lemma sequence_progress {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    start less (check : checker A) table Safe n pc v :
  check_sequences code entry start less check table = true ->
  (forall a b t, P a t -> less a b = true -> P b t) ->
  summaries_sound rt hs entry code s P Safe check ->
  covered rt hs entry code s P less check table n pc v ->
  Safe n pc v /\
  forall m next t, advances rt hs code n pc v m next t ->
    covered rt hs entry code s P less check table m next t.
Proof.
  intros Checked Weaken All (first & pre & span & tick & u & Slot & At & Ok & Seen & Facts & Path).
  destruct (verified_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ok
    (All _ _ _ At) Seen Facts Path) as [Valid Step].
  split; [exact Valid|]. intros m next t Advance.
  destruct (Step _ _ _ Advance) as [Within|[post [Target Holds]]].
  - exists first,pre,span,tick,u.
    split; [exact Slot|]. split; [exact At|]. split; [exact Ok|].
    split; [exact Seen|]. split; [exact Facts|]. eapply Inside; eassumption.
  - eapply enter_sequence; [exact Checked|exact Weaken| |exact Holds|].
    + eapply advance_arrival; [|exact Advance]. eapply prefix_reached; eassumption.
    + exact (exit_edge _ _ _ _ _ _ Ok Target).
Qed.

Theorem sequence_induction {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    start less (check : checker A) table Safe :
  check_sequences code entry start less check table = true ->
  P start s ->
  (forall a b t, P a t -> less a b = true -> P b t) ->
  summaries_sound rt hs entry code s P Safe check ->
  forall n pc v, arrives rt hs entry code s n pc v ->
    covered rt hs entry code s P less check table n pc v /\ Safe n pc v.
Proof.
  intros Checked Initial Weaken Valid.
  assert (Advance : forall n pc v m next t,
    covered rt hs entry code s P less check table n pc v ->
    advances rt hs code n pc v m next t ->
    covered rt hs entry code s P less check table m next t).
  { intros n pc v m next t Before.
    exact (proj2 (sequence_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Weaken Valid Before)
      _ _ _). }
  intros n pc v Visit.
  assert (Here : covered rt hs entry code s P less check table n pc v).
  { induction Visit as [pc Entry|n pc v name Seen IH At|
      n pc v name suffix args dst t next Seen IH At Step Next].
    - eapply enter_sequence; [exact Checked|exact Weaken|now constructor|exact Initial|].
      unfold check_sequences in Checked. rewrite !andb_true_iff, Entry in Checked. tauto.
    - eapply Advance; [exact IH|]. eapply AcrossLabel. exact At.
    - eapply Advance; [exact IH|]. eapply AcrossInstruction; eassumption. }
  split; [exact Here|].
  exact (proj1 (sequence_progress _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Weaken Valid Here)).
Qed.

(** A destination with its own row must be the beginning
    of the covering sequence. The row therefore describes
    the actual machine at every arrival, including a join. *)
Theorem covered_head {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    less (check : checker A) table n pc v pre :
  covered rt hs entry code s P less check table n pc v ->
  nth_error table pc = Some (Some pre) ->
  P pre v.
Proof.
  intros (first & k & span & tick & u & Slot & At & Ok & Seen & Facts & Path) Here.
  destruct Path as [|n pc v m next t Earlier Advance Within].
  - rewrite Slot in Here. injection Here as <-. exact Facts.
  - rewrite (no_interior_row _ _ _ _ _ Ok Within) in Here. discriminate.
Qed.

(** If no row is present, the visit has an actual predecessor
    inside a verified sequence. This also covers a fault at
    the very last instruction. *)
Theorem covered_interior {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    less (check : checker A) table n pc v :
  covered rt hs entry code s P less check table n pc v ->
  nth_error table pc = Some None ->
  exists first pre span tick u,
    nth_error table first = Some (Some pre) /\ check first pre = Some span /\
    interior first (width span) pc /\
    arrives rt hs entry code s tick first u /\ P pre u /\
    prefix rt hs code first (width span) tick u n pc v.
Proof.
  intros (first & k & span & tick & u & Slot & At & Ok & Seen & Facts & Path) Missing.
  exists first,k,span,tick,u. split; [exact Slot|]. split; [exact At|].
  split; [destruct Path; congruence|]. exact (conj Seen (conj Facts Path)).
Qed.

(** A proposed head and the head recovered from execution
    must agree when their sequences cover the same interior
    line. Otherwise the later head would occupy a row that
    had to be empty. *)
Theorem covered_prefix {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    less (check : checker A) table n pc v first pre span :
  covered rt hs entry code s P less check table n pc v ->
  nth_error table first = Some (Some pre) -> check first pre = Some span ->
  check_span less table first span = true -> interior first (width span) pc ->
  exists tick u, arrives rt hs entry code s tick first u /\ P pre u /\
    prefix rt hs code first (width span) tick u n pc v.
Proof.
  intros (head & k & part & tick & u & Slot & At & Ok & Seen & Facts & Path)
    Row Selected Valid Within.
  assert (Range : interior head (width part) pc).
  { pose proof (no_interior_row _ _ _ _ _ Valid Within) as Empty.
    destruct Path; congruence. }
  destruct (Nat.lt_trichotomy head first) as [Earlier|[Equal|Later]].
  - rewrite (no_interior_row _ _ _ _ first Ok) in Row;
      [discriminate|unfold interior in *; lia].
  - subst head. rewrite Row in Slot. injection Slot as <-.
    rewrite Selected in At. injection At as <-.
    exists tick,u. exact (conj Seen (conj Facts Path)).
  - rewrite (no_interior_row _ _ _ _ head Valid) in Slot;
      [discriminate|unfold interior in *; lia].
Qed.
