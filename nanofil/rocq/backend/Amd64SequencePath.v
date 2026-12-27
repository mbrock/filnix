(** We use a single proof for a sequence of instructions,
    but another jump can still land inside that sequence.
    We track the path from the first instruction to each
    attempted operation, even if the operation faults. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Actual paths through a sequence

    A label consumes no instruction. Every other continuing
    step chooses the undefined flags for that particular
    visit. A fault or a terminal action has no outgoing edge. *)

Inductive advances rt (hs : nat -> nat -> havoc) (code : list line) :
    nat -> nat -> machine -> nat -> nat -> machine -> Prop :=
| AcrossLabel n pc v name :
    nth_error code pc = Some (Label (LSym name)) ->
    advances rt hs code n pc v n (S pc) v
| AcrossInstruction n pc v op suffix args dst t next :
    nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs n pc) (Ins op suffix args) v = Some (Continue dst,t) ->
    next_pc code pc dst = Some next ->
    advances rt hs code n pc v (S n) next t.

Lemma advance_arrival rt hs entry code s n pc v m next t :
  arrives rt hs entry code s n pc v ->
  advances rt hs code n pc v m next t ->
  arrives rt hs entry code s m next t.
Proof.
  intros Seen Step. destruct Step.
  - eapply ArriveLabel; eassumption.
  - eapply ArriveNext; eassumption.
Qed.

(** A jump back to the beginning starts a new visit. Only
    strictly interior lines can extend the current visit. *)
Definition interior first width pc := first < pc < first + width.

Inductive prefix rt hs code first width tick u : nat -> nat -> machine -> Prop :=
| AtFirst : prefix rt hs code first width tick u tick first u
| Inside n pc v m next t :
    prefix rt hs code first width tick u n pc v ->
    advances rt hs code n pc v m next t ->
    interior first width next ->
    prefix rt hs code first width tick u m next t.

Lemma prefix_reached rt hs entry code s first width tick u n pc v :
  arrives rt hs entry code s tick first u ->
  prefix rt hs code first width tick u n pc v ->
  arrives rt hs entry code s n pc v.
Proof.
  intros Seen Path. induction Path; [exact Seen|].
  eapply advance_arrival; eassumption.
Qed.

(** ## The proof obligation for one sequence

    A summary supplies the number of lines and the facts
    available on each possible exit. The local invariant
    explains the intermediate machine states. It need not
    appear in the table or use the same kind of facts.

    We require the safety property before asking for a
    successor. This order covers a faulting load and the last
    instruction of a run as well as a continuing step. *)

Record summary (A : Type) := Summary {
  width : nat;
  exits : list (option nat * A)
}.
Arguments Summary {A} _ _.
Arguments width {A} _.
Arguments exits {A} _.

Definition assertion := nat -> nat -> machine -> Prop.

Definition departs {A : Type} (P : A -> machine -> Prop) (span : summary A) pc v :=
  exists post, In (Some pc,post) (exits span) /\ P post v.

Definition explains {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    (Safe : assertion) first pre (span : summary A) :=
  exists I : assertion,
    (forall tick u, arrives rt hs entry code s tick first u -> P pre u -> I tick first u) /\
    forall n pc v, arrives rt hs entry code s n pc v -> I n pc v ->
      Safe n pc v /\
      forall m next t, advances rt hs code n pc v m next t ->
        (interior first (width span) next /\ I m next t) \/ departs P span next t.

(** A proof about paths can serve as the invariant. The
    initial facts are needed only at the first instruction.
    Every later attempt uses the same path witness. *)
Theorem explains_from_prefix {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe first pre span :
  (forall tick u n pc v, arrives rt hs entry code s tick first u -> P pre u ->
    prefix rt hs code first (width span) tick u n pc v ->
    Safe n pc v /\
    forall m next t, advances rt hs code n pc v m next t ->
      ~ interior first (width span) next -> departs P span next t) ->
  explains rt hs entry code s P Safe first pre span.
Proof.
  intro Valid.
  exists (fun n pc v => exists tick u,
    arrives rt hs entry code s tick first u /\ P pre u /\
    prefix rt hs code first (width span) tick u n pc v).
  split.
  - intros tick u Seen Facts. exists tick,u. split; [exact Seen|].
    split; [exact Facts|constructor].
  - intros n pc v _ (tick & u & Seen & Facts & Path).
    destruct (Valid _ _ _ _ _ Seen Facts Path) as [Ok Step].
    split; [exact Ok|]. intros m next t Advance.
    destruct (lt_dec first next); destruct (lt_dec next (first + width span)).
    all: try solve [right; apply (Step _ _ _ Advance); unfold interior; lia].
    left. split; [unfold interior; lia|]. exists tick,u.
    split; [exact Seen|]. split; [exact Facts|].
    eapply Inside; [exact Path|exact Advance|unfold interior; lia].
Qed.

(** ## Joining adjacent sequences

    A successful step out of the first sequence can enter
    the second with the facts it needs. Other exits stay
    visible to the caller. A guard can therefore keep its
    failure edges when we attach the guarded operation. *)

Theorem explains_append {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe first pre middle left right destinations :
  0 < width left -> 0 < width right ->
  explains rt hs entry code s P Safe first pre left ->
  explains rt hs entry code s P Safe (first + width left) middle right ->
  (forall pc post, In (Some pc,post) (exits left) ->
    (pc = first + width left /\ post = middle) \/ In (Some pc,post) destinations) ->
  (forall pc post, In (Some pc,post) (exits right) -> In (Some pc,post) destinations) ->
  explains rt hs entry code s P Safe first pre
    (Summary (width left + width right) destinations).
Proof.
  intros Positive More [L [StartL Left]] [R [StartR Right]] Bridge Finish.
  exists (fun n pc v => L n pc v \/ R n pc v). split.
  - intros tick u Seen Facts. left. exact (StartL _ _ Seen Facts).
  - intros n pc v Seen [Before|After].
    + destruct (Left _ _ _ Seen Before) as [Ok Step].
      split; [exact Ok|]. intros m next t Advance.
      destruct (Step _ _ _ Advance) as [[Within Holds]|[post [Target Holds]]].
      * left. split; [|now left]. cbn [width]. unfold interior in *. lia.
      * destruct (Bridge _ _ Target) as [[-> ->]|Exit].
        -- left. split; [cbn [width]; unfold interior; lia|]. right.
           exact (StartR _ _ (advance_arrival _ _ _ _ _ _ _ _ _ _ _ Seen Advance) Holds).
        -- right. exists post. exact (conj Exit Holds).
    + destruct (Right _ _ _ Seen After) as [Ok Step].
      split; [exact Ok|]. intros m next t Advance.
      destruct (Step _ _ _ Advance) as [[Within Holds]|[post [Target Holds]]].
      * left. split; [|now right]. cbn [width]. unfold interior in *. lia.
      * right. exists post. exact (conj (Finish _ _ Target) Holds).
Qed.

Corollary explains_then {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe first pre middle count right :
  0 < count -> 0 < width right ->
  explains rt hs entry code s P Safe first pre (Summary count [(Some (first + count),middle)]) ->
  explains rt hs entry code s P Safe (first + count) middle right ->
  explains rt hs entry code s P Safe first pre (Summary (count + width right) (exits right)).
Proof.
  intros Positive More Left Right.
  eapply explains_append with (left := Summary count [(Some (first + count),middle)])
    (right := right); [exact Positive|exact More|exact Left|exact Right| |].
  - intros pc post [Equal|[]]. left. cbn [width]. split; congruence.
  - intros pc post Target. exact Target.
Qed.
