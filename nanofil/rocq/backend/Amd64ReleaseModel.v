(** We extend the procedure model at one direct call
    to the runtime. The emitted instruction names the
    [free] symbol directly. A returning helper gives
    us the state at the following instruction. All
    other instructions keep their ordinary semantics. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Asm Plan Layout Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Checks Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt
  Amd64NativeHeap Amd64Poll Amd64AuditWorld Amd64AuditState Amd64AuditTransfer
  Amd64AuditRegisters Amd64AuditClaims Amd64AuditCheck Amd64AuditAlloc
  Amd64AuditAllocFresh Amd64AuditAllocWorld
  Amd64AuditAllocOriginal Amd64Release Amd64ReleaseWorld Amd64ReleaseOriginal
  Amd64AuditDecode Amd64AuditDecodeProof Amd64AuditRun Amd64AuditABI
  Amd64AuditAllocCall Amd64AuditAllocStep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition release_instruction := ins0 "call" [sym release_target].

Definition direct_release l :=
  match l with
  | Ins op None [arg] => match arg with
    | OSym (ELit (LSym name)) =>
      String.eqb op "call" && String.eqb name release_target
    | _ => false end
  | _ => false
  end.

Lemma direct_release_spec l :
  direct_release l = true <-> l = release_instruction.
Proof.
  split; [|intros ->; reflexivity].
  destruct l as [| |op [suffix|] args|]; try discriminate.
  destruct args as [|arg [|arg' tail]]; try discriminate.
  destruct arg; try discriminate. destruct e; try discriminate. destruct a; try discriminate.
  cbn [direct_release]. rewrite andb_true_iff, !String.eqb_eq. intros [-> ->]. reflexivity.
Qed.

Definition release_step rt h l v :=
  if direct_release l then
    option_map (fun t => (Continue None,t)) (call_helper rt release_target v)
  else procedure_step rt h l v.

Inductive release_arrives rt (hs : nat -> nat -> havoc) entry (code : list line) s :
    nat -> nat -> machine -> Prop :=
| ReleaseEntry pc :
    label_pc code entry = Some pc ->
    release_arrives rt hs entry code s 0 pc s
| ReleaseLabel n pc u name :
    release_arrives rt hs entry code s n pc u ->
    nth_error code pc = Some (Label (LSym name)) ->
    release_arrives rt hs entry code s n (S pc) u
| ReleaseNext n pc u op suffix args dst v next :
    release_arrives rt hs entry code s n pc u ->
    nth_error code pc = Some (Ins op suffix args) ->
    release_step rt (hs n pc) (Ins op suffix args) u = Some (Continue dst,v) ->
    next_pc code pc dst = Some next ->
    release_arrives rt hs entry code s (S n) next v.

(** ## A view for the existing checker

    The procedure checker already knows how to follow
    returning calls through the procedure linkage table.
    We give it a view of the direct call in that form.
    Labels, instruction indices and all other lines
    stay in place. *)

Definition release_view l :=
  if direct_release l then ins0 "call" [plt release_target] else l.

Definition release_code code := map release_view code.

Lemma release_step_view rt h l v :
  procedure_step rt h (release_view l) v = release_step rt h l v.
Proof. unfold release_view, release_step. destruct (direct_release l); reflexivity. Qed.

Lemma release_label code name :
  label_pc (release_code code) name = label_pc code name.
Proof.
  unfold release_code. induction code as [|l tail IH]; [reflexivity|].
  cbn [map label_pc]. rewrite IH.
  destruct l as [| |m z args|]; try reflexivity.
  unfold release_view. destruct (direct_release _); reflexivity.
Qed.

Lemma release_next code pc dst :
  next_pc (release_code code) pc dst = next_pc code pc dst.
Proof. destruct dst; [apply release_label|reflexivity]. Qed.

Lemma release_nth code pc l :
  nth_error code pc = Some l -> nth_error (release_code code) pc = Some (release_view l).
Proof. intro Here. unfold release_code. now rewrite nth_error_map, Here. Qed.

Lemma release_seen rt hs entry code s n pc v :
  release_arrives rt hs entry code s n pc v ->
  arrives rt hs entry (release_code code) s n pc v.
Proof.
  intro Seen. induction Seen as [pc Entry|k pc u name Visit IH At|
    k pc u op suffix args dst v next Visit IH At Step Next].
  - constructor. now rewrite release_label.
  - exact (ArriveLabel _ _ _ _ _ _ _ _ _ IH (release_nth _ _ _ At)).
  - rewrite <- (release_step_view rt _ _ _) in Step.
    rewrite <- release_next in Next.
    pose proof (release_nth _ _ _ At) as Here.
    unfold release_view in Step, Here. destruct (direct_release _) eqn:Call.
    + unfold ins0 in Step,Here. eapply ArriveNext; eassumption.
    + eapply ArriveNext; eassumption.
Qed.

Lemma release_from_view rt hs entry code s n pc v :
  arrives rt hs entry (release_code code) s n pc v ->
  release_arrives rt hs entry code s n pc v.
Proof.
  intro Seen. induction Seen as [pc Entry|k pc u name Visit IH At|
    k pc u op suffix args dst v next Visit IH At Step Next].
  - constructor. now rewrite <- release_label.
  - unfold release_code in At. rewrite nth_error_map in At.
    destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    injection At as Eq. unfold release_view in Eq. destruct (direct_release l); [discriminate|].
    rewrite Eq in Here. eapply ReleaseLabel; eassumption.
  - unfold release_code in At. rewrite nth_error_map in At.
    destruct (nth_error code pc) as [l|] eqn:Here; [|discriminate].
    injection At as Eq. rewrite <- Eq, release_step_view in Step.
    rewrite release_next in Next.
    destruct l; try discriminate. eapply ReleaseNext; eassumption.
Qed.

Theorem release_iff rt hs entry code s n pc v :
  release_arrives rt hs entry code s n pc v <->
  arrives rt hs entry (release_code code) s n pc v.
Proof. split; [apply release_seen|apply release_from_view]. Qed.
