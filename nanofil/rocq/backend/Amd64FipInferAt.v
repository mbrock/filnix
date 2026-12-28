(** Table inference normally decodes every instruction.
    A proof about a symbolic literal can supply its opcode
    at one known line. We split each scan around that line
    and prove that the ordinary inference produces exactly
    the same table whenever the actual line decodes as
    claimed. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64ProcedureLoop
  Amd64AuditDecode Amd64AuditTable Amd64AuditInfer Amd64ProcedureBounds.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Splitting a scan

    The rows before and after the instruction use the
    ordinary inference pass. At the selected instruction
    we apply the same transfer function to the supplied
    opcode and add its successors to the table. *)

Section Inference.
Context {A : Type}.
Variable code : list line.
Variable weaker : A -> A -> bool.
Variable transfer : nat -> A -> opcode -> option A.
Variable meet : A -> A -> A.

Local Definition scan := Amd64AuditInfer.infer_pass code weaker transfer meet.

Local Lemma scan_app prefix suffix start state :
  scan start (prefix ++ suffix) state =
  scan (start + List.length prefix) suffix (scan start prefix state).
Proof.
  revert start state. induction prefix as [|l tail IH]; intros start state.
  - now rewrite Nat.add_0_r.
  - unfold scan in *. cbn [app List.length Amd64AuditInfer.infer_pass].
    now rewrite Nat.add_succ_r, IH.
Qed.

Definition scan_at pc op state :=
  let before := scan 0 (firstn pc code) state in
  let after :=
    match nth_error (fst before) pc with
    | Some (Some pre) =>
        match transfer pc pre op with
        | Some post =>
            fold_left (fun acc dst => Amd64AuditInfer.add_edge weaker meet post acc
              (next_pc code pc dst)) (successors op) before
        | None => before
        end
    | _ => before
    end in
  scan (S pc) (skipn (S pc) code) after.

Lemma scan_at_exact pc op name suffix args state :
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  scan 0 code state = scan_at pc op state.
Proof.
  intros At Decode.
  assert (Range : pc < List.length code) by (apply nth_error_Some; congruence).
  rewrite <- (firstn_skipn pc code) at 1.
  rewrite scan_app, length_firstn, Nat.min_l by lia.
  rewrite (Amd64ProcedureBounds.tail_line _ _ _ At).
  unfold scan_at. cbv zeta.
  remember (scan 0 (firstn pc code) state) as before.
  unfold scan. cbn [Nat.add Amd64AuditInfer.infer_pass].
  unfold Amd64AuditInfer.infer_line. cbn [line_transfer]. rewrite Decode.
  destruct (nth_error (fst before) pc) as [[pre|]|]; try reflexivity.
  destruct (transfer pc pre op); reflexivity.
Qed.

(** ## Repeating the scans

    The fuel and the stopping test are unchanged. The
    proof applies after any number of rounds, including
    a scan that leaves all rows unchanged. *)

Fixpoint rounds_at fuel pc op table :=
  match fuel with
  | O => table
  | S k =>
      let '(result,changed) := scan_at pc op (table,false) in
      if changed then rounds_at k pc op result else result
  end.

Definition infer_at fuel entry start pc op :=
  let initial := repeat None (List.length code) in
  let tab := fst (Amd64AuditInfer.add_edge weaker meet start (initial,false) (label_pc code entry)) in
  rounds_at fuel pc op tab.

Theorem infer_at_exact fuel entry start pc op name suffix args :
  nth_error code pc = Some (Ins name suffix args) ->
  audit_decode (Ins name suffix args) = Some op ->
  infer_table fuel code entry start weaker transfer meet = infer_at fuel entry start pc op.
Proof.
  intros At Decode. unfold infer_table, infer_at. cbv zeta.
  generalize (fst (Amd64AuditInfer.add_edge weaker meet start
    (repeat None (List.length code),false) (label_pc code entry))).
  induction fuel as [|k IH]; intros table; [reflexivity|].
  cbn [Amd64AuditInfer.infer_passes rounds_at].
  rewrite <- (scan_at_exact _ _ _ _ _ _ At Decode). unfold scan.
  destruct (Amd64AuditInfer.infer_pass _ _ _ _ _ _ _) as [result []]; [apply IH|reflexivity].
Qed.
End Inference.
