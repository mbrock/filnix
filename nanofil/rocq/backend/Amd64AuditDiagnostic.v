(** A failed audit can point to an unsupported instruction,
    a failed transfer or a missing fact on an edge. We
    report the first rejected entry in the certificate and
    prove that the diagnostic agrees with the checker.

    This is a reason for rejecting a proposed table. The
    table may be incomplete, and its rejection alone tells
    us nothing about whether a particular line will run. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64ProcedureLoop Amd64AuditDecode Amd64AuditTable.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Edges and destinations

    A missing label has no destination. A resolved target
    must have an entry in the table, and the incoming
    facts must justify the precondition recorded there. *)

Inductive edge_issue :=
| UnknownTarget
| OutsideTable (next : nat)
| NoFacts (next : nat)
| InsufficientFacts (next : nat).

Definition edge_diagnostic {A : Type} (weaker : A -> A -> bool)
    (table : list (option A)) (post : A) (target : option nat) :=
  match target with
  | None => Some UnknownTarget
  | Some pc =>
      match nth_error table pc with
      | None => Some (OutsideTable pc)
      | Some None => Some (NoFacts pc)
      | Some (Some pre) =>
          if weaker post pre then None else Some (InsufficientFacts pc)
      end
  end.

Lemma edge_diagnostic_spec {A : Type} (weaker : A -> A -> bool) table post target :
  edge_diagnostic weaker table post target = None <->
  checked_edge weaker table post target = true.
Proof.
  unfold edge_diagnostic, checked_edge. destruct target as [next|].
  - destruct (nth_error table next) as [[pre|]|]; try (split; discriminate).
    destruct (weaker post pre); split; congruence.
  - split; discriminate.
Qed.

Inductive line_issue :=
| MissingLine
| UnsupportedLine
| RejectedTransfer
| RejectedEdge (destination : option string) (reason : edge_issue).

Local Fixpoint inspect_edges {A : Type} code (weaker : A -> A -> bool) table pc post targets :=
  match targets with
  | [] => None
  | dst :: rest =>
      match edge_diagnostic weaker table post (next_pc code pc dst) with
      | Some issue => Some (RejectedEdge dst issue)
      | None => inspect_edges code weaker table pc post rest
      end
  end.

Local Lemma inspect_edges_spec {A : Type} code (weaker : A -> A -> bool) table pc post targets :
  inspect_edges code weaker table pc post targets = None <->
  forallb (fun dst => checked_edge weaker table post (next_pc code pc dst)) targets = true.
Proof.
  induction targets as [|dst rest IH]; [split; reflexivity|].
  cbn [inspect_edges forallb].
  rewrite andb_true_iff, <- edge_diagnostic_spec, <- IH.
  destruct (edge_diagnostic _ _ _ _); split; intuition discriminate.
Qed.

(** ## Scanning in table order

    The diagnostic uses the same decoder, transfer and
    successor list as the checker. A conditional branch
    can therefore report a missing fallthrough entry or
    a missing target entry. *)

Definition line_diagnostic {A : Type} code (weaker : A -> A -> bool)
    transfer table pc pre :=
  match nth_error code pc with
  | None => Some MissingLine
  | Some l =>
      match line_transfer transfer pc pre l with
      | None =>
          match audit_decode l with
          | None => Some UnsupportedLine
          | Some _ => Some RejectedTransfer
          end
      | Some (post,targets) => inspect_edges code weaker table pc post targets
      end
  end.

Lemma line_diagnostic_spec {A : Type} code (weaker : A -> A -> bool) transfer table pc pre :
  line_diagnostic code weaker transfer table pc pre = None <->
  certified_line code weaker transfer table pc pre = true.
Proof.
  unfold line_diagnostic, certified_line.
  destruct (nth_error code pc) as [l|]; [|split; discriminate].
  destruct (line_transfer _ _ _ l) as [[post targets]|]; [apply inspect_edges_spec|].
  destruct (audit_decode l); split; discriminate.
Qed.

Inductive control_issue :=
| LengthMismatch (code_size table_size : nat)
| RejectedEntry (reason : edge_issue)
| RejectedLine (pc : nat) (reason : line_issue).

Local Fixpoint inspect_rows {A : Type} code (weaker : A -> A -> bool)
    transfer table pc (rows : list (option A)) :=
  match rows with
  | [] => None
  | Some pre :: rest =>
      match line_diagnostic code weaker transfer table pc pre with
      | Some issue => Some (pc,issue)
      | None => inspect_rows code weaker transfer table (S pc) rest
      end
  | None :: rest => inspect_rows code weaker transfer table (S pc) rest
  end.

Local Lemma inspect_rows_spec {A : Type} code (weaker : A -> A -> bool)
    transfer table pc rows :
  inspect_rows code weaker transfer table pc rows = None <->
  check_rows code weaker transfer table pc rows = true.
Proof.
  revert pc. induction rows as [|[pre|] rest IH]; intro pc;
    cbn [inspect_rows check_rows]; [split; reflexivity| |apply IH].
  pose proof (line_diagnostic_spec code weaker transfer table pc pre) as Spec.
  destruct (line_diagnostic _ _ _ _ _ _), (certified_line _ _ _ _ _ _);
    first [apply IH|split; discriminate|exfalso; intuition discriminate].
Qed.

Definition diagnose_control {A : Type} (code : list line) (entry : string)
    (start : A) (weaker : A -> A -> bool) (transfer : nat -> A -> opcode -> option A)
    (table : list (option A)) : option control_issue :=
  if Nat.eqb (List.length code) (List.length table) then
    match edge_diagnostic weaker table start (label_pc code entry) with
    | Some issue => Some (RejectedEntry issue)
    | None => option_map (fun '(pc,issue) => RejectedLine pc issue)
                  (inspect_rows code weaker transfer table 0 table)
    end
  else Some (LengthMismatch (List.length code) (List.length table)).

Theorem diagnose_control_spec {A : Type} code entry (start : A) weaker transfer table :
  diagnose_control code entry start weaker transfer table = None <->
  check_control code entry start weaker transfer table = true.
Proof.
  unfold diagnose_control, check_control. rewrite !andb_true_iff.
  rewrite <- edge_diagnostic_spec, <- inspect_rows_spec.
  destruct (Nat.eqb _ _), (edge_diagnostic _ _ _ _), (inspect_rows _ _ _ _ _ _)
    as [[pc issue]|]; intuition discriminate.
Qed.

(** ## The first rejected line

    When the report names a line, the table has a
    precondition at that position. Each earlier occupied
    slot passed its own line check. *)

Local Lemma first_in_rows {A : Type} code (weaker : A -> A -> bool)
    transfer table rows base pc issue :
  inspect_rows code weaker transfer table base rows = Some (pc,issue) ->
  exists i pre,
    pc = base + i /\ nth_error rows i = Some (Some pre) /\
    line_diagnostic code weaker transfer table pc pre = Some issue /\
    forall j a, j < i -> nth_error rows j = Some (Some a) ->
      certified_line code weaker transfer table (base+j) a = true.
Proof.
  revert base. induction rows as [|slot rest IH]; intro base; [discriminate|].
  cbn [inspect_rows].
  assert (Later : (forall a, slot = Some a ->
                     certified_line code weaker transfer table base a = true) ->
                   inspect_rows code weaker transfer table (S base) rest =
                     Some (pc,issue) ->
                   exists i pre,
                     pc = base + i /\ nth_error (slot::rest) i = Some (Some pre) /\
                     line_diagnostic code weaker transfer table pc pre = Some issue /\
                     forall j a, j < i -> nth_error (slot::rest) j = Some (Some a) ->
                       certified_line code weaker transfer table (base+j) a = true).
  { intros Current Found. destruct (IH _ Found) as (i & pre & Pos & At & Bad & Earlier).
    exists (S i),pre. split; [lia|]. split; [exact At|]. split; [exact Bad|].
    intros [|j] a Before Seen.
    - rewrite Nat.add_0_r. apply Current. now injection Seen.
    - rewrite Nat.add_succ_r. exact (Earlier j a ltac:(lia) Seen). }
  destruct slot as [pre|]; [|apply Later; discriminate].
  destruct (line_diagnostic _ _ _ _ _ _) as [problem|] eqn:Here.
  - intro Found. injection Found as <- <-.
    exists 0,pre. split; [lia|]. split; [reflexivity|]. split; [exact Here|].
    intros j a Earlier. lia.
  - apply Later. intros a Eq. injection Eq as <-. apply line_diagnostic_spec. exact Here.
Qed.

Theorem diagnose_first_line {A : Type} code entry (start : A) weaker transfer table pc issue :
  diagnose_control code entry start weaker transfer table = Some (RejectedLine pc issue) ->
  exists pre, nth_error table pc = Some (Some pre) /\
    line_diagnostic code weaker transfer table pc pre = Some issue /\
    certified_line code weaker transfer table pc pre = false /\
    forall j a, j < pc -> nth_error table j = Some (Some a) ->
      certified_line code weaker transfer table j a = true.
Proof.
  unfold diagnose_control. destruct (Nat.eqb _ _); [|discriminate].
  destruct (edge_diagnostic _ _ _ _); [discriminate|].
  destruct (inspect_rows _ _ _ _ _ _) as [[p issue']|] eqn:Rows; [|discriminate].
  intro Found. injection Found as -> ->.
  destruct (first_in_rows _ _ _ _ _ _ _ _ Rows)
    as (i & pre & -> & At & Bad & Earlier).
  exists pre. split; [exact At|]. split; [exact Bad|]. split; [|exact Earlier].
  apply Bool.not_true_is_false. rewrite <- line_diagnostic_spec, Bad. discriminate.
Qed.

(** ## Explaining rejection

    The decoder can fail before the transfer even runs.
    A successful transfer can instead leave facts that
    do not suffice at a successor. These statements recover
    the exact failing test for each diagnosis. *)

Definition edge_cause {A : Type} (weaker : A -> A -> bool) table post target issue :=
  match issue with
  | UnknownTarget => target = None
  | OutsideTable pc => target = Some pc /\ nth_error table pc = None
  | NoFacts pc => target = Some pc /\ nth_error table pc = Some None
  | InsufficientFacts pc =>
      target = Some pc /\ exists pre, nth_error table pc = Some (Some pre) /\
        weaker post pre = false
  end.

Lemma edge_explained {A : Type} (weaker : A -> A -> bool) table post target issue :
  edge_diagnostic weaker table post target = Some issue ->
  edge_cause weaker table post target issue.
Proof.
  unfold edge_diagnostic. destruct target as [pc|].
  - destruct (nth_error table pc) as [[pre|]|] eqn:At.
    + destruct (weaker post pre) eqn:Fits; [discriminate|].
      intro Found. injection Found as <-. split; [reflexivity|]. exists pre. auto.
    + intro Found. injection Found as <-. exact (conj eq_refl At).
    + intro Found. injection Found as <-. exact (conj eq_refl At).
  - intro Found. injection Found as <-. reflexivity.
Qed.

Local Lemma inspected_edge {A : Type} code (weaker : A -> A -> bool)
    table pc post targets issue :
  inspect_edges code weaker table pc post targets = Some issue ->
  exists dst reason, issue = RejectedEdge dst reason /\ In dst targets /\
    edge_cause weaker table post (next_pc code pc dst) reason.
Proof.
  induction targets as [|dst rest IH]; [discriminate|]. cbn [inspect_edges].
  destruct (edge_diagnostic _ _ _ _) as [reason|] eqn:Edge.
  - intro Found. injection Found as <-. exists dst,reason.
    split; [reflexivity|]. split; [now left|]. exact (edge_explained _ _ _ _ _ Edge).
  - intro Found. destruct (IH Found) as (target & why & -> & InTail & Bad).
    exists target,why. split; [reflexivity|]. split; [now right|exact Bad].
Qed.

Definition line_cause {A : Type} code (weaker : A -> A -> bool)
    transfer table pc pre issue :=
  match issue with
  | MissingLine => nth_error code pc = None
  | UnsupportedLine =>
      exists l, nth_error code pc = Some l /\ audit_decode l = None /\
        line_transfer transfer pc pre l = None
  | RejectedTransfer =>
      exists l op, nth_error code pc = Some l /\ audit_decode l = Some op /\
        transfer pc pre op = None
  | RejectedEdge dst reason =>
      exists l post targets, nth_error code pc = Some l /\
        line_transfer transfer pc pre l = Some (post,targets) /\ In dst targets /\
        edge_cause weaker table post (next_pc code pc dst) reason
  end.

Lemma line_explained {A : Type} code (weaker : A -> A -> bool)
    transfer table pc pre issue :
  line_diagnostic code weaker transfer table pc pre = Some issue ->
  line_cause code weaker transfer table pc pre issue.
Proof.
  unfold line_diagnostic. destruct (nth_error code pc) as [l|] eqn:At.
  - destruct (line_transfer _ _ _ _) as [[post targets]|] eqn:Line.
    + intro Found. destruct (inspected_edge _ _ _ _ _ _ _ Found)
        as (dst & reason & -> & Member & Bad).
      exists l,post,targets. exact (conj At (conj Line (conj Member Bad))).
    + destruct (audit_decode l) as [op|] eqn:Decoded; intro Found; injection Found as <-.
      * exists l,op. split; [exact At|]. split; [exact Decoded|].
        destruct l; try discriminate. unfold line_transfer in Line.
        rewrite Decoded in Line. destruct (transfer pc pre op); [discriminate|reflexivity].
      * exists l. exact (conj At (conj Decoded Line)).
  - intro Found. injection Found as <-. exact At.
Qed.

Theorem diagnose_control_explained {A : Type} code entry (start : A)
    weaker transfer table issue :
  diagnose_control code entry start weaker transfer table = Some issue ->
  check_control code entry start weaker transfer table = false /\
  match issue with
  | LengthMismatch expected actual =>
      expected = List.length code /\ actual = List.length table /\ expected <> actual
  | RejectedEntry reason =>
      edge_cause weaker table start (label_pc code entry) reason
  | RejectedLine pc reason =>
      exists pre, nth_error table pc = Some (Some pre) /\
        line_cause code weaker transfer table pc pre reason /\
        forall j a, j < pc -> nth_error table j = Some (Some a) ->
          certified_line code weaker transfer table j a = true
  end.
Proof.
  intro Found. split.
  - apply Bool.not_true_is_false. rewrite <- diagnose_control_spec, Found. discriminate.
  - unfold diagnose_control in Found. destruct (Nat.eqb _ _) eqn:Length.
    + destruct (edge_diagnostic _ _ _ _) as [reason|] eqn:Entry.
      * injection Found as <-. exact (edge_explained _ _ _ _ _ Entry).
      * destruct (inspect_rows _ _ _ _ _ _) as [[pc reason]|] eqn:Rows; [|discriminate].
        injection Found as <-.
        destruct (first_in_rows _ _ _ _ _ _ _ _ Rows) as (i & pre & -> & At & Bad & Before).
        exists pre. split; [exact At|]. split; [eapply line_explained; exact Bad|exact Before].
    + injection Found as <-. split; [reflexivity|]. split; [reflexivity|].
      now apply Nat.eqb_neq.
Qed.
