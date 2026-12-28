(** A local function can have two names at the same address.
    We prove that a call through the private name reaches
    only states that the checker has already covered from
    the typed entry. The machine follows the actual label
    on the call instruction. *)

From Stdlib Require Import List String Bool ZArith.
From Backend Require Import Asm Layout Regs Amd64Machine Amd64ProcedureLoop
  Amd64LoopPredecessor Amd64AuditInterface Amd64FipCheck Amd64FipModel
  Amd64FipProfiles.
Import ListNotations.
Local Open Scope nat_scope.

(** ## The first step

    The machine starts on the line after the label it finds.
    When the two labels are consecutive, the typed entry
    takes one step over the private label. That step leaves
    the registers, memory and flags unchanged. *)

Lemma private_alias_labels file name p :
  private_alias file name p = true ->
  name = private_label (cx_name (context (inputs p))) /\
  exists i, label_pc (body_lines file) (profile_name p) = Some i /\
    nth_error (body_lines file) i = Some (Label (LSym name)) /\
    label_pc (body_lines file) name = Some (S i).
Proof.
  unfold private_alias. destruct (String.eqb _ _) eqn:Name; [|discriminate].
  destruct (label_pc _ (profile_name p)) as [i|]; [|discriminate].
  destruct (label_pc _ name) as [j|] eqn:Entry; [|discriminate].
  rewrite Nat.eqb_eq. intros <-. split; [now apply String.eqb_eq|].
  destruct (label_pc_source _ _ _ Entry) as (k & Same & At). injection Same as <-.
  exists i. now repeat split.
Qed.

Lemma target_entry file rt link calls name p s pc :
  select_target file name = Some p ->
  label_pc (code (image file)) name = Some pc ->
  visits (image file) rt link calls (profile_name p) s pc s.
Proof.
  intros Found At. destruct (target_found _ _ _ Found) as [_ [->|Alias]].
  - now constructor.
  - destruct (private_alias_labels _ _ _ Alias) as (_ & i & Start & Label & Entry).
    change (label_pc (body_lines file) name = Some pc) in At.
    rewrite Entry in At. injection At as <-.
    eapply VisitLabel; [now constructor|exact Label].
Qed.

(** ## Following the rest of the execution

    Both visits now start at the same line with the same
    machine. We replay each instruction with its original
    flag choices and each call with its original return. *)

Theorem target_visits file rt link calls name p s pc v :
  select_target file name = Some p ->
  visits (image file) rt link calls name s pc v ->
  visits (image file) rt link calls (profile_name p) s pc v.
Proof.
  intros Found Seen. induction Seen.
  - eapply target_entry; eassumption.
  - eapply VisitLabel; eassumption.
  - eapply VisitInstruction; eassumption.
  - eapply VisitCall; eassumption.
Qed.

Lemma target_finishes file rt link calls name p s target t :
  select_target file name = Some p ->
  finishes (image file) rt link calls name s target t ->
  finishes (image file) rt link calls (profile_name p) s target t.
Proof.
  intros Found (pc & v & op & suffix & args & h & Seen & Rest).
  exists pc,v,op,suffix,args,h. split; [|exact Rest].
  exact (target_visits _ _ _ _ _ _ _ _ _ Found Seen).
Qed.
