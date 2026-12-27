(** We prove that a table passes the ordinary control
    checker when one instruction contains a variable literal.
    The emitter can tell us which operation that line should
    perform. We check the table with the proposed operation
    and prove separately that decoding the real line gives
    that operation.

    This separation lets Rocq compute the entire table while
    leaving the literal symbolic. All transfers and branch
    targets still use the real code. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64ProcedureLoop
  Amd64AuditDecode Amd64AuditTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition check_at {A : Type} (code : list line) (entry : string) (start : A)
    (weaker : A -> A -> bool) (transfer : nat -> A -> opcode -> option A)
    (table : list (option A)) (pc : nat) (op : opcode) : bool :=
  Nat.eqb (List.length code) (List.length table) &&
  checked_edge weaker table start (label_pc code entry) &&
  check_rows code weaker transfer table 0 (firstn pc table) &&
  match nth_error table pc with
  | Some (Some pre) =>
      match transfer pc pre op with
      | Some post => forallb (fun dst => checked_edge weaker table post (next_pc code pc dst))
                       (successors op)
      | None => false
      end
  | _ => false
  end &&
  check_rows code weaker transfer table (S pc) (skipn (S pc) table).

(** ## Putting the rows back together

    We split the table at a row that carries facts.
    All three parts of the check see the full table, so
    a jump across the split must still satisfy its target. *)

Lemma rows_split {A : Type} code weaker transfer (table : list (option A)) pc pre rows start :
  nth_error rows pc = Some (Some pre) ->
  check_rows code weaker transfer table start (firstn pc rows) = true ->
  certified_line code weaker transfer table (start + pc) pre = true ->
  check_rows code weaker transfer table (S (start + pc)) (skipn (S pc) rows) = true ->
  check_rows code weaker transfer table start rows = true.
Proof.
  revert rows start. induction pc as [|pc IH]; intros [|head tail] start; try discriminate.
  - intros At _ Check Rest. cbn in At. injection At as ->.
    rewrite Nat.add_0_r in Check, Rest.
    cbn [check_rows]. rewrite Check. exact Rest.
  - intros At Before Check After.
    rewrite Nat.add_succ_r in Check, After.
    cbn [firstn check_rows] in Before. cbn [check_rows].
    destruct head as [first|].
    + destruct (certified_line _ _ _ _ _ first); [|discriminate].
      eapply IH; eassumption.
    + eapply IH; eassumption.
Qed.

Theorem check_at_sound {A : Type} code entry start weaker transfer
    (table : list (option A)) pc op name suffix args :
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  check_at code entry start weaker transfer table pc op = true ->
  check_control code entry start weaker transfer table = true.
Proof.
  intros At Decode. unfold check_at, check_control.
  rewrite !andb_true_iff.
  intros [[[Header Before] Middle] After]. split; [exact Header|].
  destruct (nth_error table pc) as [[pre|]|] eqn:Here; try discriminate.
  eapply rows_split; [exact Here|exact Before| |exact After].
  cbn [Nat.add]. unfold certified_line. rewrite At.
  cbn [line_transfer]. rewrite Decode. destruct (transfer pc pre op); exact Middle.
Qed.
