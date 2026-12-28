(** We check a certificate for every reachable line in
    a procedure. A table entry gives facts that must hold
    on each visit to the line. An empty entry claims that
    execution cannot arrive there.

    The checker verifies the entry point and every edge
    out of a line with facts. It considers both paths of
    a conditional branch. A direct jump has one successor,
    and a return or a call to the failure handler has none. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditDecode.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Possible successors

    An absent jump target means that control continues
    at the following line. The procedure model resolves
    a named target to the line after its label. An overflow
    check can terminate execution or fall through. *)

Definition successors (op : opcode) : list (option string) :=
  match op with
  | Jump None target => [Some target]
  | Jump (Some _) target => [Some target;None]
  | Return | Fail | Trap => []
  | _ => [None]
  end.

Lemma continues_to rt h op v dst t :
  audit_step rt h op v = Some (Continue dst,t) -> In dst (successors op).
Proof.
  destruct op; cbn [audit_step successors];
    try match goal with
    | |- (if ?cond then _ else _) = _ -> _ => destruct cond
    | |- (match ?t with _ => _ end) = _ -> _ => destruct t
    | |- option_map _ ?x = _ -> _ => destruct x; cbn [option_map]
    end; try discriminate; try solve [intro Step; injection Step as <- _; now left].

  - destruct (condition_holds CondAE (flags v)); [discriminate|].
    intro Step. injection Step as <- _. now left.
  - destruct cc as [cc|].
    + destruct (condition_holds cc (flags v)); intro Step; injection Step as <- _; cbn; auto.
    + intro Step. injection Step as <- _. now left.
Qed.

(** ## Validating the table

    The abstract domain supplies a transfer function for
    instructions and a comparison for incoming facts.
    The facts recorded at the destination must follow
    from the facts supplied by the edge. *)

Definition checked_edge {A : Type} (weaker : A -> A -> bool)
    (table : list (option A)) (post : A) (target : option nat) : bool :=
  match target with
  | Some pc =>
      match nth_error table pc with
      | Some (Some pre) => weaker post pre
      | _ => false
      end
  | None => false
  end.

Definition line_transfer {A : Type} (transfer : nat -> A -> opcode -> option A)
    (pc : nat) (pre : A) (l : line) : option (A * list (option string)) :=
  match l with
  | Label (LSym _) => Some (pre,[None])
  | Ins _ _ _ =>
      match audit_decode l with
      | Some op => option_map (fun post => (post,successors op)) (transfer pc pre op)
      | None => None
      end
  | _ => None
  end.

Definition certified_line {A : Type} (code : list line) (weaker : A -> A -> bool)
    (transfer : nat -> A -> opcode -> option A) (table : list (option A))
    (pc : nat) (pre : A) : bool :=
  match nth_error code pc with
  | Some l =>
      match line_transfer transfer pc pre l with
      | Some (post,targets) =>
          forallb (fun dst => checked_edge weaker table post (next_pc code pc dst)) targets
      | None => false
      end
  | None => false
  end.

Fixpoint check_rows {A : Type} (code : list line) (weaker : A -> A -> bool)
    (transfer : nat -> A -> opcode -> option A) (table : list (option A))
    (pc : nat) (rows : list (option A)) : bool :=
  match rows with
  | [] => true
  | slot :: tail =>
      match slot with
      | None => check_rows code weaker transfer table (S pc) tail
      | Some pre =>
          if certified_line code weaker transfer table pc pre
          then check_rows code weaker transfer table (S pc) tail
          else false
      end
  end.

Definition check_control {A : Type} (code : list line) (entry : string) (start : A)
    (weaker : A -> A -> bool) (transfer : nat -> A -> opcode -> option A)
    (table : list (option A)) : bool :=
  Nat.eqb (List.length code) (List.length table) &&
  checked_edge weaker table start (label_pc code entry) &&
  check_rows code weaker transfer table 0 table.

(** ## Using a certificate

    For each occupied slot, the checker has inspected
    the line at that position. For each accepted edge,
    the destination has an occupied slot. *)

Lemma edge_accepted {A : Type} (weaker : A -> A -> bool) table post pc :
  checked_edge weaker table post (Some pc) = true ->
  exists pre, nth_error table pc = Some (Some pre) /\ weaker post pre = true.
Proof.
  cbn [checked_edge]. destruct (nth_error table pc) as [[pre|]|] eqn:At; try discriminate.
  intro Weak. exists pre. auto.
Qed.

Local Lemma row_accepted {A : Type} code (weaker : A -> A -> bool) transfer table pc rows i pre :
  check_rows code weaker transfer table pc rows = true ->
  nth_error rows i = Some (Some pre) ->
  certified_line code weaker transfer table (pc+i) pre = true.
Proof.
  revert pc i. induction rows as [|[a|] rows IH]; intros pc [|i] Checked At;
    try discriminate; cbn [check_rows] in Checked.
  - injection At as ->. rewrite Nat.add_0_r.
    destruct (certified_line _ _ _ _ _ _); [reflexivity|discriminate].
  - destruct (certified_line _ _ _ _ _ _) eqn:Accepted in Checked; [|discriminate].
    rewrite Nat.add_succ_r. exact (IH (S pc) i Checked At).
  - rewrite Nat.add_succ_r. exact (IH (S pc) i Checked At).
Qed.

Lemma certified_at {A : Type} code entry (start : A) weaker transfer table pc pre :
  check_control code entry start weaker transfer table = true ->
  nth_error table pc = Some (Some pre) ->
  certified_line code weaker transfer table pc pre = true.
Proof.
  unfold check_control. rewrite andb_true_iff. intros (_ & Rows) At.
  exact (row_accepted _ _ _ _ _ _ _ _ Rows At).
Qed.

Lemma certified_label {A : Type} code (weaker : A -> A -> bool) transfer table pc pre name :
  certified_line code weaker transfer table pc pre = true ->
  nth_error code pc = Some (Label (LSym name)) ->
  checked_edge weaker table pre (Some (S pc)) = true.
Proof.
  unfold certified_line. intros Checked At. rewrite At in Checked.
  apply andb_true_iff in Checked. exact (proj1 Checked).
Qed.

Lemma certified_instruction {A : Type} code (weaker : A -> A -> bool)
    transfer table pc pre name suffix args :
  certified_line code weaker transfer table pc pre = true ->
  nth_error code pc = Some (Ins name suffix args) ->
  exists op post,
    audit_decode (Ins name suffix args) = Some op /\
    transfer pc pre op = Some post /\
    forall dst, In dst (successors op) ->
      checked_edge weaker table post (next_pc code pc dst) = true.
Proof.
  unfold certified_line. intros Checked At. rewrite At in Checked.
  unfold line_transfer in Checked.
  destruct (audit_decode _) as [op|] eqn:Decoded; [|discriminate].
  destruct (transfer pc pre op) as [post|] eqn:Trans; [|discriminate].
  exists op,post. split; [reflexivity|]. split; [exact Trans|].
  exact (proj1 (forallb_forall _ _) Checked).
Qed.

(** ## Induction over visits

    An invariant can depend on the abstract state and
    the current machine. To propagate it over an edge
    we use the instruction theorem and then the comparison
    at the destination. This argument also covers edges
    back to a previously visited line. *)

Definition transfer_preserves {A : Type} rt hs entry code s
    (transfer : nat -> A -> opcode -> option A) (P : A -> machine -> Prop) :=
  forall n pc v pre l op post dst t,
    arrives rt hs entry code s n pc v ->
    nth_error code pc = Some l ->
    audit_decode l = Some op ->
    P pre v ->
    transfer pc pre op = Some post ->
    audit_step rt (hs n pc) op v = Some (Continue dst,t) ->
    P post t.

(** An edge may use facts that follow from arrival at its
    destination. We give the comparison proof the actual
    visit and table lookup so that it can justify such a
    fact from the preceding instructions. *)
Theorem control_induction_at {A : Type} rt hs entry code s (start : A)
    weaker transfer table (P : A -> machine -> Prop) :
  (forall h l op v, audit_decode l = Some op ->
    procedure_step rt h l v = audit_step rt h op v) ->
  check_control code entry start weaker transfer table = true ->
  P start s ->
  (forall n pc a b v, arrives rt hs entry code s n pc v ->
    nth_error table pc = Some (Some b) -> P a v -> weaker a b = true -> P b v) ->
  transfer_preserves rt hs entry code s transfer P ->
  forall n pc v, arrives rt hs entry code s n pc v ->
  exists pre, nth_error table pc = Some (Some pre) /\ P pre v /\
    certified_line code weaker transfer table pc pre = true.
Proof.
  intros Decoded Checked Initial Weak Preserved.
  assert (Enter : forall post pc v n, arrives rt hs entry code s n pc v -> P post v ->
    checked_edge weaker table post (Some pc) = true ->
    exists pre, nth_error table pc = Some (Some pre) /\ P pre v /\
      certified_line code weaker transfer table pc pre = true).
  { intros post pc v n Visit Holds Edge. destruct (edge_accepted _ _ _ _ Edge) as (pre & At & Fits).
    exists pre. split; [exact At|]. split; [exact (Weak _ _ _ _ _ Visit At Holds Fits)|].
    exact (certified_at _ _ _ _ _ _ _ _ Checked At). }
  intros n pc v Visit. pose proof Visit as Current. induction Visit as
    [pc Entry|n pc u name Visit IH At|n pc u name suffix args dst v next Visit IH At Step Next].
  - eapply (Enter start); [exact Current|exact Initial|]. unfold check_control in Checked.
    rewrite Entry, !andb_true_iff in Checked. exact (proj2 (proj1 Checked)).
  - destruct (IH Visit) as (pre & _ & Holds & Certified). eapply (Enter pre); [exact Current|exact Holds|].
    exact (certified_label _ _ _ _ _ _ _ Certified At).
  - destruct (IH Visit) as (pre & _ & Holds & Certified).
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Certified At)
      as (op & post & Decode & Transfer & Edges).
    rewrite (Decoded _ _ _ _ Decode) in Step.
    eapply (Enter post); [exact Current| |].
    + exact (Preserved _ _ _ _ _ _ _ _ _ Visit At Decode Holds Transfer Step).
    + rewrite <- Next. apply Edges. exact (continues_to _ _ _ _ _ _ Step).
Qed.

(** A comparison that only forgets facts needs no information
    about the destination. *)
Theorem control_induction {A : Type} rt hs entry code s (start : A)
    weaker transfer table (P : A -> machine -> Prop) :
  (forall h l op v, audit_decode l = Some op ->
    procedure_step rt h l v = audit_step rt h op v) ->
  check_control code entry start weaker transfer table = true ->
  P start s ->
  (forall a b v, P a v -> weaker a b = true -> P b v) ->
  transfer_preserves rt hs entry code s transfer P ->
  forall n pc v, arrives rt hs entry code s n pc v ->
  exists pre, nth_error table pc = Some (Some pre) /\ P pre v /\
    certified_line code weaker transfer table pc pre = true.
Proof.
  intros Decoded Checked Initial Weak Preserved.
  eapply control_induction_at; [exact Decoded|exact Checked|exact Initial| |exact Preserved].
  intros n pc a b v _ _ Holds Edge. exact (Weak _ _ _ Holds Edge).
Qed.
