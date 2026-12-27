(** We can mix a proof about a sequence with the ordinary
    checker for individual instructions. A label leads to
    its successor. An instruction can have several exits,
    and we use the decoder to cover every continuing step. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditDecode
  Amd64AuditDecodeProof Amd64AuditTable Amd64SequencePath
  Amd64SequenceTable Amd64SequenceControl.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Summaries for one line

    We resolve the branch targets in the complete procedure.
    The facts produced by the instruction apply on every
    continuing edge, including the edge after a label. *)

Definition line_summary {A : Type} code pc (post : A) targets :=
  Summary 1 (map (fun dst => (next_pc code pc dst,post)) targets).

Definition single {A : Type} code (transfer : nat -> A -> opcode -> option A)
    : checker A :=
  fun pc pre =>
    match nth_error code pc with
    | Some l => option_map (fun p => line_summary code pc (fst p) (snd p))
        (line_transfer transfer pc pre l)
    | None => None
    end.

Lemma explains_one {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    (Safe : assertion) pc pre span :
  (forall n v, arrives rt hs entry code s n pc v -> P pre v ->
    Safe n pc v /\
    forall m next t, advances rt hs code n pc v m next t -> departs P span next t) ->
  explains rt hs entry code s P Safe pc pre span.
Proof.
  intro Step. exists (fun _ i v => i = pc /\ P pre v). split.
  - intros n v _ Facts. now split.
  - intros n i v Seen [-> Facts]. destruct (Step _ _ Seen Facts) as [Ok Exit].
    split; [exact Ok|]. intros m next t Advance. right. now apply (Exit m).
Qed.

Lemma explains_label {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    (Safe : assertion) pc pre name :
  nth_error code pc = Some (Label (LSym name)) ->
  (forall n v, arrives rt hs entry code s n pc v -> P pre v -> Safe n pc v) ->
  explains rt hs entry code s P Safe pc pre (line_summary code pc pre [None]).
Proof.
  intros At Ok. apply explains_one. intros n v Seen Facts.
  split; [exact (Ok _ _ Seen Facts)|].
  intros m next t Advance. inversion Advance; subst; [|congruence].
  exists pre. split; [now left|exact Facts].
Qed.

Lemma explains_instruction {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    (Safe : assertion) pc pre name suffix args op post :
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  (forall n v, arrives rt hs entry code s n pc v -> P pre v ->
    Safe n pc v /\
    forall dst t, audit_step rt (hs n pc) op v = Some (Continue dst,t) -> P post t) ->
  explains rt hs entry code s P Safe pc pre (line_summary code pc post (successors op)).
Proof.
  intros At Decode Ok. apply explains_one. intros n v Seen Facts.
  destruct (Ok _ _ Seen Facts) as [Before After]. split; [exact Before|].
  intros m next t Advance.
  inversion Advance as [|? ? ? name' suffix' args' dst ? ? At' Step Next]; subst;
    [congruence|].
  rewrite At in At'. injection At' as <- <- <-.
  rewrite (audit_decode_sound _ _ _ _ _ Decode) in Step.
  exists post. split; [|exact (After _ _ Step)].
  apply in_map_iff. exists dst. split; [now rewrite Next|].
  exact (continues_to _ _ _ _ _ _ Step).
Qed.

(** ## Combining checkers

    A proof of the usual transfer rule lets us keep the
    ordinary checker wherever the compiler emitted no
    special sequence. At a selected line we can require a
    separate checker to recognize the expected sequence. *)

Theorem single_sound {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    (Safe : assertion) (transfer : nat -> A -> opcode -> option A) :
  (forall pc name pre n v, nth_error code pc = Some (Label (LSym name)) ->
    arrives rt hs entry code s n pc v -> P pre v -> Safe n pc v) ->
  (forall pc name suffix args pre op post n v,
    nth_error code pc = Some (Ins name suffix args) ->
    audit_decode (Ins name suffix args) = Some op ->
    transfer pc pre op = Some post ->
    arrives rt hs entry code s n pc v -> P pre v ->
    Safe n pc v /\
    forall dst t, audit_step rt (hs n pc) op v = Some (Continue dst,t) -> P post t) ->
  summaries_sound rt hs entry code s P Safe (single code transfer).
Proof.
  intros AtLabel AtInsn pc pre span Checked. unfold single in Checked.
  destruct (nth_error code pc) as [[[|name]| |name suffix args|]|] eqn:At;
    try discriminate.
  - injection Checked as <-. eapply explains_label; [exact At|].
    intros n v. exact (AtLabel _ _ _ n v At).
  - cbn [line_transfer] in Checked.
    destruct (audit_decode (Ins name suffix args)) as [op|] eqn:Decode; [|discriminate].
    destruct (transfer pc pre op) as [post|] eqn:Test; [|discriminate].
    injection Checked as <-. eapply explains_instruction; [exact At|exact Decode|].
    intros n v. exact (AtInsn _ _ _ _ _ _ _ n v At Decode Test).
Qed.

Definition require_at {A : Type} first (special : A -> option (summary A))
    (other : checker A) : checker A :=
  fun pc pre => if Nat.eqb first pc then special pre else other pc pre.

Lemma require_at_sound {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe first special (other : checker A) :
  (forall pre span, special pre = Some span ->
    explains rt hs entry code s P Safe first pre span) ->
  summaries_sound rt hs entry code s P Safe other ->
  summaries_sound rt hs entry code s P Safe (require_at first special other).
Proof.
  intros Special Other pc pre span. unfold require_at.
  destruct (Nat.eqb first pc) eqn:At; [|apply Other].
  apply Nat.eqb_eq in At. subst pc. apply Special.
Qed.

(** ## Straight-line code

    A straight-line sequence can stop early, for example
    because a load faults. Whenever it continues beyond its
    last instruction, it reaches the next line with the
    advertised facts. *)

Definition straight {A : Type} pc count (post : A) :=
  Summary count [(Some (pc + count),post)].

Lemma straight_line {A : Type} code pc (post : A) :
  line_summary code pc post [None] = straight pc 1 post.
Proof. unfold straight. rewrite Nat.add_1_r. reflexivity. Qed.

Lemma straight_then {A : Type} rt hs entry code s (P : A -> machine -> Prop)
    Safe pc pre middle post n m :
  0 < n -> 0 < m ->
  explains rt hs entry code s P Safe pc pre (straight pc n middle) ->
  explains rt hs entry code s P Safe (pc + n) middle (straight (pc + n) m post) ->
  explains rt hs entry code s P Safe pc pre (straight pc (n + m) post).
Proof.
  intros N M Left Right. unfold straight. rewrite Nat.add_assoc.
  exact (explains_then rt hs entry code s P Safe pc pre middle n
    (straight (pc + n) m post) N M Left Right).
Qed.
