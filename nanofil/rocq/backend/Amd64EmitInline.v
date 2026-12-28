(** A single IR instruction can emit branches and local
    labels. We place a row at each label and check that
    all incoming edges supply its facts. Each instruction
    can then compose with the rest of the block without
    knowing where that block jumps. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax.
From Backend Require Import Asm Layout EmitInst Text Amd64AuditState Amd64AuditFacts
  Amd64AuditClaims Amd64AuditCheck Amd64AuditTable Amd64EmitChain Amd64EmitLinks
  Amd64EmitGraph Amd64EmitArrival Amd64EmitSequence Amd64EmitRoute.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Describing an instruction

    The emitter uses the block name, the position
    of the instruction and a tag to name each local
    label. A certificate records the same position
    and tag. Its rows can also describe instructions
    that introduce no labels. *)

Inductive inline_part :=
| Steps (ls : list line) (rows : list (option knowledge))
| Mark (index : Z) (tag : string) (input : knowledge).

Definition part_lines cx b part :=
  match part with
  | Steps ls _ => ls
  | Mark i tag _ => [label (local_label cx b (decimal i) tag)]
  end.

Definition inline_code cx b := flat_map (part_lines cx b).

Fixpoint prepend_parts cx b parts r :=
  match parts with
  | [] => r
  | Steps ls rows :: rest => before_route ls rows (prepend_parts cx b rest r)
  | Mark i tag k :: rest =>
      Route [] [] (label_route (local_label cx b (decimal i) tag) k (prepend_parts cx b rest r))
  end.

Lemma prepend_code cx b parts r :
  route_code (prepend_parts cx b parts r) = inline_code cx b parts ++ route_code r.
Proof.
  unfold inline_code. induction parts as [|[ls rows|i tag k] parts IH]; [reflexivity| |].
  - cbn [prepend_parts flat_map part_lines]. now rewrite before_code, IH, app_assoc.
  - cbn [prepend_parts flat_map part_lines app].
    unfold route_code at 1. cbn [first_lines route_labels app].
    now rewrite label_route_code, IH.
Qed.

Lemma prepend_append cx b left right r :
  prepend_parts cx b (left ++ right) r = prepend_parts cx b left (prepend_parts cx b right r).
Proof. induction left as [|[|] left IH]; cbn [prepend_parts app]; congruence. Qed.

Lemma remaining_labels cx b parts r :
  incl (route_labels r) (route_labels (prepend_parts cx b parts r)).
Proof.
  induction parts as [|[|] rest IH]; [apply incl_refl|exact IH|].
  intros f Member. right. now apply IH.
Qed.

Lemma inline_label cx b parts r f :
  In f (route_labels (prepend_parts cx b parts r)) ->
  In f (route_labels r) \/
  exists i tag k, In (Mark i tag k) parts /\
    frag_name f = local_label cx b (decimal i) tag /\ frag_start f = k.
Proof.
  induction parts as [|part parts IH]; [now left|].
  assert (Keep : In f (route_labels (prepend_parts cx b parts r)) ->
    In f (route_labels r) \/
    exists i tag k, In (Mark i tag k) (part :: parts) /\
      frag_name f = local_label cx b (decimal i) tag /\ frag_start f = k).
  { intro Hit. destruct (IH Hit) as [Member|(i & tag & k & Member & Facts)].
    - now left.
    - right. exists i,tag,k. split; [now right|exact Facts]. }
  destruct part as [ls rows|i tag k]; [exact Keep|].
  intros [<-|Later]; [|now apply Keep].
  right. exists i,tag,k. split; [now left|now split].
Qed.


(** ## Checking a sequence in context

    The continuation can start with further instructions
    or a label. A proof for an instruction specifies
    the facts that it needs on entry and supplies on
    fallthrough. The graph supplies every jump to an
    internal label. *)

Definition inline_ok a code cx table b pre parts post :=
  forall r out,
    graph_edges code table (route_labels (prepend_parts cx b parts r)) ->
    checked_route a code cx table post r out ->
    checked_route a code cx table pre (prepend_parts cx b parts r) out.

Lemma inline_edges code cx table b parts r :
  graph_edges code table (route_labels (prepend_parts cx b parts r)) ->
  graph_edges code table (route_labels r).
Proof.
  intros Edges f Member. exact (Edges _ (remaining_labels _ _ _ _ _ Member)).
Qed.

Lemma mark_edge code cx table b parts r i tag k :
  graph_edges code table (route_labels (prepend_parts cx b parts r)) ->
  In (Mark i tag k) parts ->
  checked_edge weaker table k
    (Amd64ProcedureLoop.label_pc code (local_label cx b (decimal i) tag)) = true.
Proof.
  induction parts as [|[ls rows|j t v] parts IH]; intros Edges Member; [contradiction| |].
  - destruct Member as [Bad|Member]; [discriminate|exact (IH Edges Member)].
  - destruct Member as [Same|Member].
    + injection Same as <- <- <-. exact (Edges _ (or_introl eq_refl)).
    + apply IH; [|exact Member]. intros f Here. apply Edges. now right.
Qed.

Lemma inline_nil a code cx table b k :
  inline_ok a code cx table b k [] k.
Proof. now intros r out Links Run. Qed.

Lemma inline_steps a code cx table b k ls rows post :
  sequence_ok a code cx table k ls rows (Some post) ->
  inline_ok a code cx table b k [Steps ls rows] post.
Proof. intros Run r out _ Tail. exact (route_before _ _ _ _ _ _ _ _ _ _ Run Tail). Qed.

Lemma inline_mark a code cx table b k i tag :
  inline_ok a code cx table b k [Mark i tag k] k.
Proof.
  intros r out _ Tail. split; [apply sequence_nil|].
  exact (route_checked _ _ _ _ _ _ _ _ Tail).
Qed.

Lemma inline_join a code cx table b k left mid right post :
  inline_ok a code cx table b k left mid ->
  inline_ok a code cx table b mid right post ->
  inline_ok a code cx table b k (left ++ right) post.
Proof.
  intros First Next r out Edges Tail. rewrite prepend_append in Edges |- *.
  apply First; [exact Edges|]. apply Next; [|exact Tail].
  exact (inline_edges _ _ _ _ _ _ Edges).
Qed.

Lemma inline_enter a code cx table b k parts post more :
  inline_ok a code cx table b k parts post -> weaker more k = true ->
  inline_ok a code cx table b more parts post.
Proof.
  intros Body Drop r out Edges Tail.
  exact (route_enter _ _ _ _ _ _ _ _ (Body _ _ Edges Tail) Drop).
Qed.

Lemma inline_weaken a code cx table b k parts post less :
  inline_ok a code cx table b k parts post -> weaker post less = true ->
  inline_ok a code cx table b k parts less.
Proof.
  intros Body Drop r out Edges Tail. apply Body; [exact Edges|].
  exact (route_enter _ _ _ _ _ _ _ _ Tail Drop).
Qed.


(** ## Separating local labels

    Different instructions use different indices. Within
    one instruction each tag identifies a single entry
    state. These two properties suffice even if a label
    has many incoming edges. *)

Definition indexed_by (P : Z -> Prop) parts :=
  forall i tag k, In (Mark i tag k) parts ->
    P i /\ forall other, In (Mark i tag other) parts -> k = other.

Lemma steps_indexed P ls rows : indexed_by P [Steps ls rows].
Proof. intros i tag k [Bad|[]]. discriminate. Qed.

Lemma indexed_cons i here rest :
  indexed_by (eq i) here -> indexed_by (Z.le (i + 1)) rest ->
  indexed_by (Z.le i) (here ++ rest).
Proof.
  intros This Later j tag k Member.
  apply in_app_or in Member as [Head|Tail].
  - destruct (This _ _ _ Head) as [Eq Same]. split; [lia|].
    intros other More. apply in_app_or in More as [H|H]; [now apply Same|].
    pose proof (proj1 (Later _ _ _ H)). lia.
  - destruct (Later _ _ _ Tail) as [Lt Same]. split; [lia|].
    intros other More. apply in_app_or in More as [H|H]; [|now apply Same].
    pose proof (proj1 (This _ _ _ H)). lia.
Qed.
