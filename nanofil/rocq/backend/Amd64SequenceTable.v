(** We put facts at the first line of each verified sequence.
    An exit from another sequence must find facts at its
    destination. An interior line cannot have such a row,
    so a branch cannot bypass the beginning of a sequence.

    A row can describe a single ordinary instruction, a
    guard with several exits or a larger verified fragment.
    The control proof uses the same test for all three. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditTable Amd64SequencePath.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Checking a table

    The proposer may supply any facts and any partition
    into sequences. The checker verifies the entry, the
    space occupied by each sequence and all its exits. *)

Definition checker (A : Type) := nat -> A -> option (summary A).

Definition vacant {A : Type} (table : list (option A)) pc :=
  match nth_error table pc with Some None => true | _ => false end.

Definition check_span {A : Type} less (table : list (option A)) first span :=
  (0 <? width span) && (first + width span <=? List.length table) &&
  forallb (vacant table) (seq (S first) (width span - 1)) &&
  forallb (fun e => checked_edge less table (snd e) (fst e)) (exits span).

Definition check_head {A : Type} less (check : checker A) table first :=
  match nth_error table first with
  | Some (Some pre) =>
      match check first pre with
      | Some span => check_span less table first span
      | None => false
      end
  | Some None => true
  | None => false
  end.

Definition check_sequences {A : Type} code entry start less (check : checker A) table :=
  Nat.eqb (List.length code) (List.length table) &&
  checked_edge less table start (label_pc code entry) &&
  forallb (check_head less check table) (seq 0 (List.length table)).

Lemma head_checked {A : Type} code entry start less (check : checker A) table first pre :
  check_sequences code entry start less check table = true ->
  nth_error table first = Some (Some pre) ->
  exists span, check first pre = Some span /\ check_span less table first span = true.
Proof.
  unfold check_sequences. rewrite andb_true_iff, forallb_forall.
  intros [_ Rows] At.
  assert (Range : first < List.length table) by (apply nth_error_Some; congruence).
  specialize (Rows first (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Range))).
  unfold check_head in Rows. rewrite At in Rows.
  destruct (check first pre) as [span|]; [|discriminate].
  exists span. now split.
Qed.

Lemma no_interior_row {A : Type} less (table : list (option A)) first span pc :
  check_span less table first span = true -> interior first (width span) pc ->
  nth_error table pc = Some None.
Proof.
  unfold check_span, interior. rewrite !andb_true_iff.
  intros [[_ Empty] _] Bounds.
  apply forallb_forall with (x := pc) in Empty; [|apply in_seq; lia].
  unfold vacant in Empty. destruct (nth_error _ _) as [[|]|]; congruence.
Qed.

Lemma exit_edge {A : Type} less (table : list (option A)) first span pc post :
  check_span less table first span = true -> In (Some pc,post) (exits span) ->
  checked_edge less table post (Some pc) = true.
Proof.
  unfold check_span. rewrite andb_true_iff, forallb_forall.
  intros [_ Exits] Here. exact (Exits _ Here).
Qed.

Theorem exit_not_interior {A : Type} less (table : list (option A)) first span pc post :
  check_span less table first span = true -> In (Some pc,post) (exits span) ->
  ~ interior first (width span) pc.
Proof.
  intros Checked Exit Inside.
  destruct (edge_accepted _ _ _ _ (exit_edge _ _ _ _ _ _ Checked Exit))
    as (pre & Slot & _).
  rewrite (no_interior_row _ _ _ _ _ Checked Inside) in Slot. discriminate.
Qed.
