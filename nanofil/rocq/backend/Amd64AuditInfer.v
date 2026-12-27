(** We generate a candidate table of facts for a native
    procedure. Starting at the entry label, we propagate
    facts through instructions and combine the information
    arriving at each destination.

    The search can stop at a fuel limit. The checker
    inspects its result independently, so a failed decode,
    a missing target or a premature stop cannot by itself
    certify a procedure. *)

From Stdlib Require Import List String Bool.
From Backend Require Import Asm Amd64ProcedureLoop Amd64AuditDecode Amd64AuditTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Adding an edge

    We record the facts of the first edge to each line.
    An additional edge can leave those facts intact or
    require a weaker entry. A flag records whether any
    entry has changed during this pass. *)

Local Fixpoint set_entry {A : Type} (pc : nat) (a : A) (table : list (option A)) :=
  match pc,table with
  | O,_ :: rest => Some a :: rest
  | S k,slot :: rest => slot :: set_entry k a rest
  | _,[] => []
  end.

Local Definition add_edge {A : Type} (weaker : A -> A -> bool) (meet : A -> A -> A)
    (post : A) (state : list (option A) * bool) (target : option nat) :=
  let table := fst state in
  match target with
  | Some pc =>
      match nth_error table pc with
      | Some None => (set_entry pc post table,true)
      | Some (Some old) =>
          if weaker post old then state else (set_entry pc (meet old post) table,true)
      | None => state
      end
  | None => state
  end.

(** ## Scanning in program order

    An edge to a later line can affect its transfer in
    the current pass. A back edge can require another
    pass, so the fuel counts complete scans. *)

Local Definition infer_line {A : Type} (code : list line) (weaker : A -> A -> bool)
    (transfer : nat -> A -> opcode -> option A) (meet : A -> A -> A)
    (pc : nat) (l : line) (state : list (option A) * bool) :=
  match nth_error (fst state) pc with
  | Some (Some pre) =>
      match line_transfer transfer pc pre l with
      | Some (post,targets) =>
          fold_left (fun acc dst => add_edge weaker meet post acc (next_pc code pc dst))
            targets state
      | None => state
      end
  | _ => state
  end.

Local Fixpoint infer_pass {A : Type} code (weaker : A -> A -> bool)
    transfer meet pc (rest : list line) state :=
  match rest with
  | [] => state
  | l :: tail =>
      let next := infer_line code weaker transfer meet pc l state in
      infer_pass code weaker transfer meet (S pc) tail next
  end.

Local Fixpoint infer_passes {A : Type} fuel code (weaker : A -> A -> bool)
    transfer meet table :=
  match fuel with
  | O => table
  | S more =>
      let '(result,changed) := infer_pass code weaker transfer meet 0 code (table,false) in
      if changed then infer_passes more code weaker transfer meet result else result
  end.

Definition infer_table {A : Type} fuel (code : list line) (entry : string) (start : A)
    (weaker : A -> A -> bool) (transfer : nat -> A -> opcode -> option A)
    (meet : A -> A -> A) : list (option A) :=
  let initial := repeat None (List.length code) in
  let table := fst (add_edge weaker meet start (initial,false) (label_pc code entry)) in
  infer_passes fuel code weaker transfer meet table.

Definition infer_control {A : Type} fuel code entry (start : A) weaker transfer meet :=
  let table := infer_table fuel code entry start weaker transfer meet in
  if check_control code entry start weaker transfer table then Some table else None.

Lemma inferred_checked {A : Type} fuel code entry (start : A) weaker transfer meet table :
  infer_control fuel code entry start weaker transfer meet = Some table ->
  check_control code entry start weaker transfer table = true.
Proof.
  unfold infer_control. destruct (check_control _ _ _ _ _ _) eqn:Checked; [|discriminate].
  intro Found. injection Found as <-. exact Checked.
Qed.
