(** We propose facts only at the destinations of sequence
    exits. A two-instruction load transfers its facts straight
    to the next sequence. If a separate branch also reaches
    the load's second line, the proposed table records that
    conflict and the checker rejects the overlap. *)

From Stdlib Require Import List String Bool.
From Backend Require Import Asm Amd64ProcedureLoop Amd64AuditInfer
  Amd64SequencePath Amd64SequenceTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Proposing a table

    The search combines facts on incoming edges just like
    the ordinary procedure checker. Each scan can use facts
    that earlier lines in the same scan supplied. A back
    edge may call for another scan. *)

Definition infer_head {A : Type} (less : A -> A -> bool) (meet : A -> A -> A)
    (check : checker A) (state : list (option A) * bool) pc :=
  match nth_error (fst state) pc with
  | Some (Some pre) =>
      match check pc pre with
      | Some span =>
          fold_left (fun acc e => Amd64AuditInfer.add_edge less meet (snd e) acc (fst e))
            (exits span) state
      | None => state
      end
  | _ => state
  end.

Fixpoint infer_heads {A : Type} fuel less meet (check : checker A)
    (table : list (option A)) :=
  match fuel with
  | O => table
  | S more =>
      let '(result,changed) :=
        fold_left (infer_head less meet check) (seq 0 (List.length table)) (table,false) in
      if changed then infer_heads more less meet check result else result
  end.

Definition sequence_table {A : Type} fuel (code : list line) entry (start : A)
    less meet (check : checker A) :=
  let initial := repeat None (List.length code) in
  let table := fst (Amd64AuditInfer.add_edge less meet start (initial,false)
    (label_pc code entry)) in
  infer_heads fuel less meet check table.

(** ## Checking the result

    Every exit must justify an entry in the finished table.
    We check this even when the search ran out of fuel.
    Its stopping condition has no place in the proof. *)

Definition infer_sequences {A : Type} fuel code entry (start : A)
    less meet (check : checker A) :=
  let table := sequence_table fuel code entry start less meet check in
  check_sequences code entry start less check table.

Lemma inferred_sequences_checked {A : Type} fuel code entry (start : A)
    less meet (check : checker A) :
  infer_sequences fuel code entry start less meet check = true ->
  exists table, check_sequences code entry start less check table = true.
Proof.
  intro Checked. exists (sequence_table fuel code entry start less meet check).
  exact Checked.
Qed.
