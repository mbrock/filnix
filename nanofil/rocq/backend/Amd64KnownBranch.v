(** A pointer made from an integer can have a zero
    [[capability]]. The emitted code sets the lower word
    to zero, tests it and jumps to the failure handler.
    Following the fallthrough would make the auditor ask
    who authorized a header read that never happens.

    We keep a small fact as we walk the instructions.
    A label forgets the fact because control can enter
    there. Every jump that we predict must take the
    predicted edge on every visit to the instruction. *)

From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Layout Amd64Word Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64AuditDecode Amd64AuditDecodeProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Facts that hold on every visit

    A move can establish a zero register. A test of
    that register establishes the zero flag. We forget
    the fact at every other instruction. *)

Inductive zero_fact := Unknown | ZeroIn (r : gpr) | ZeroFlag.

Definition fact_holds fact v :=
  match fact with
  | Unknown => True
  | ZeroIn r => get_reg S64 r v = 0
  | ZeroFlag => flags v ZF = true
  end.

Definition after_opcode fact op :=
  match op with
  | Ordinary (IMov S64 (SImm 0) r) => ZeroIn r
  | Ordinary (IBinary BTest S64 (SReg x) y) =>
      match fact with
      | ZeroIn r => if gpr_eqb x r && gpr_eqb y r then ZeroFlag else Unknown
      | _ => Unknown
      end
  | _ => Unknown
  end.

Definition next_fact fact l :=
  match audit_decode l with
  | Some op => after_opcode fact op
  | None => Unknown
  end.

Lemma next_fact_step rt h l v t fact :
  fact_holds fact v ->
  procedure_step rt h l v = Some (Continue None,t) ->
  fact_holds (next_fact fact l) t.
Proof.
  intro Holds. unfold next_fact.
  destruct (audit_decode l) as [op|] eqn:Dec; [|exact (fun _ => I)].
  rewrite (audit_decode_sound rt h _ _ v Dec).
  destruct op; try exact (fun _ => I).
  destruct i; try exact (fun _ => I).
  - destruct z, a; try exact (fun _ => I).
    destruct n; try exact (fun _ => I).
    intro Step. injection Step as <-. cbn [after_opcode fact_holds]. unfold get_reg. rewrite regs_set_reg_64. reflexivity.
  - destruct o, z, a; try exact (fun _ => I).
    destruct fact as [|r'|]; try exact (fun _ => I).
    cbn [after_opcode].
    destruct (gpr_eqb r r' && gpr_eqb d r') eqn:Regs; [|exact (fun _ => I)].
    rewrite andb_true_iff, !gpr_eqb_eq in Regs. destruct Regs as [-> ->].
    intro Step. injection Step as <-.
    cbn [fact_holds audit_step step binary_writes source_value] in *.
    rewrite Holds. reflexivity.
Qed.

Fixpoint before fact code pc :=
  match pc with
  | O => fact
  | S k =>
      match nth_error code k with
      | Some l => next_fact (before fact code k) l
      | None => Unknown
      end
  end.

Definition fact_at := before Unknown.

Theorem visit_fact rt hs entry code s n pc v :
  arrives rt hs entry code s n pc v ->
  fact_holds (fact_at code pc) v.
Proof.
  revert n v. induction pc as [|pc IH]; intros n v Visit; [exact I|].
  cbn [fact_at before]. destruct (nth_error code pc) as [l|] eqn:At; [|exact I].
  destruct l as [lbl|op|op suffix args|d]; try exact I.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Visit At)
    as (k & u & _ & Before & Step).
  exact (next_fact_step _ _ _ _ _ _ (IH _ _ Before) Step).
Qed.

(** ## Predicting the branch

    The prediction only affects the audit. We leave
    every label in place and use the same target as
    the original conditional jump. *)

Definition known_target fact op :=
  match op,fact with
  | Some (Jump (Some CondE) name),ZeroFlag => Some name
  | _,_ => None
  end.

Definition predicted fact l := known_target fact (audit_decode l).

Definition go_to name := Ins "jmp" None [OSym (ELit (LSym name))].

Theorem prediction_step rt hs entry code s n pc v l target :
  arrives rt hs entry code s n pc v -> nth_error code pc = Some l ->
  predicted (fact_at code pc) l = Some target ->
  audit_decode l = Some (Jump (Some CondE) target) /\
  procedure_step rt (hs n pc) l v = Some (Continue (Some target), v).
Proof.
  intros Visit At. pose proof (visit_fact _ _ _ _ _ _ _ _ Visit) as Holds.
  unfold predicted.
  destruct (audit_decode l) as [op|] eqn:Dec; [|discriminate].
  destruct op; try discriminate. destruct cc as [cc|]; [|discriminate].
  destruct cc; try discriminate. destruct (fact_at code pc); try discriminate. intro E. injection E as ->.
  split; [reflexivity|]. rewrite (audit_decode_sound rt (hs n pc) _ _ _ Dec).
  cbn [audit_step condition_holds]. cbn [fact_holds] in Holds. now rewrite Holds.
Qed.

(** ## Scanning a function

    The scan produces a second listing for the auditor.
    It returns nothing if it cannot simplify a single
    jump, so we can avoid a second audit in that case. *)

Fixpoint branch_copy fact code :=
  match code with
  | [] => None
  | l :: rest =>
      let tail := branch_copy (next_fact fact l) rest in
      match predicted fact l with
      | Some target =>
          Some (go_to target :: match tail with Some copy => copy | None => rest end)
      | None => option_map (cons l) tail
      end
  end.

Definition resolved fact code :=
  match branch_copy fact code with
  | Some copy => copy
  | None => code
  end.

Lemma resolved_cons fact l rest :
  resolved fact (l :: rest) =
    (match predicted fact l with Some target => go_to target | None => l end) ::
      resolved (next_fact fact l) rest.
Proof.
  unfold resolved. cbn [branch_copy].
  destruct (predicted _ _), (branch_copy _ _); reflexivity.
Qed.

Lemma resolved_label fact code name :
  label_pc (resolved fact code) name = label_pc code name.
Proof.
  revert fact. induction code as [|l rest IH]; intro fact; [reflexivity|].
  rewrite resolved_cons. cbn [label_pc]. rewrite IH.
  destruct l as [lbl|op|op suffix args|d]; try reflexivity.
  destruct (predicted _ _); reflexivity.
Qed.

Lemma before_cons fact l rest pc :
  before fact (l :: rest) (S pc) = before (next_fact fact l) rest pc.
Proof.
  induction pc as [|pc IH]; [reflexivity|].
  cbn [before nth_error] in *. rewrite IH. reflexivity.
Qed.

Theorem resolved_at fact code pc l :
  nth_error code pc = Some l ->
  nth_error (resolved fact code) pc =
    Some (match predicted (before fact code pc) l with
          | Some target => go_to target
          | None => l
          end).
Proof.
  revert fact code. induction pc as [|pc IH]; intros fact [|first rest] At; try discriminate.
  - injection At as ->. rewrite resolved_cons. reflexivity.
  - rewrite resolved_cons, before_cons. exact (IH _ _ At).
Qed.

(** ## Lifting a visit

    The second listing reaches the same instruction with
    the same state and step count as the original. This
    includes visits where the next memory operation faults. *)

Theorem resolved_visit rt hs entry code s n pc v :
  arrives rt hs entry code s n pc v ->
  arrives rt hs entry (resolved Unknown code) s n pc v.
Proof.
  intro Visit. induction Visit as
    [pc Start|n pc u name Before IH At|n pc u op z args dst v next Before IH At Step Next].
  - constructor. now rewrite resolved_label.
  - eapply ArriveLabel; [exact IH|].
    exact (resolved_at Unknown _ _ _ At).
  - pose proof (resolved_at Unknown _ _ _ At) as Line.
    assert (Next' : next_pc (resolved Unknown code) pc dst = Some next).
    { destruct dst; [cbn [next_pc resume_pc]; now rewrite resolved_label|exact Next]. }
    destruct (predicted _ _) as [target|] eqn:Decision.
    + destruct (prediction_step _ _ _ _ _ _ _ _ _ _ Before At Decision) as [_ Unique].
      rewrite Unique in Step. injection Step as <- <-.
      unfold go_to in Line. eapply ArriveNext; [exact IH|exact Line|reflexivity|exact Next'].
    + eapply ArriveNext; eassumption.
Qed.

(** ## Ruling out an attempted access

    We can also use the prediction directly. If a
    straight sequence of instructions follows the
    branch, no label lets the machine enter it. *)

Fixpoint skipped code pc :=
  match pc with
  | O => false
  | S k =>
      match nth_error code k with
      | Some (Ins op z args as l) =>
          match predicted (fact_at code k) l with
          | Some _ => true
          | None => skipped code k
          end
      | _ => false
      end
  end.

Theorem skipped_unreachable code pc :
  skipped code pc = true ->
  forall rt hs entry s n v, ~ arrives rt hs entry code s n pc v.
Proof.
  induction pc as [|pc IH]; [discriminate|].
  cbn [skipped].
  destruct (nth_error code pc) as [[lbl|op|op z args|d]|] eqn:At; try discriminate.
  intros Dead rt hs entry s n v Visit.
  destruct (arrives_predecessor _ _ _ _ _ _ _ _ _ _ _ Visit At)
    as (k & u & _ & Before & Step).
  destruct (predicted _ _) as [target|] eqn:Decision.
  - destruct (prediction_step _ _ _ _ _ _ _ _ _ _ Before At Decision) as [_ Taken].
    congruence.
  - exact (IH Dead _ _ _ _ _ _ Before).
Qed.
