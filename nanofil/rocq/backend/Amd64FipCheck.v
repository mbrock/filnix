(** We check direct calls to scalar procedures in one assembly
    file. A call must name an entry that the file itself
    supplies. The checker uses the caller's stack and thread
    facts at the call instruction. It checks the callee from
    its own entry with fresh register facts. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64Labels
  Amd64Procedure Amd64ProcedureLoop Amd64AuditClaims Amd64AuditDecode
  Amd64AuditTable Amd64AuditInfer Amd64FipStack Amd64FipFacts.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The catalogue

    Each entry gives the name of the implementation and the
    byte depth of its frame. We look up the exact target of
    the instruction. A thunk or an indirect call cannot use
    this rule. *)

Record routine := Routine { entry : string; depth : Z }.
Record assembly := Assembly { code : list line; catalogue : list routine }.

Definition resolve file name :=
  find (fun proc => String.eqb name (entry proc)) (catalogue file).

Lemma resolved file name proc :
  resolve file name = Some proc ->
  In proc (catalogue file) /\ name = entry proc.
Proof.
  unfold resolve. intro Found. apply find_some in Found.
  now rewrite String.eqb_eq in Found.
Qed.

Definition direct_target l :=
  match l with
  | Ins "call" None [OSym (ELit (LSym name))] => Some name
  | _ => None
  end.

Definition call_site file pc :=
  match nth_error (code file) pc with
  | Some l => direct_target l
  | None => None
  end.

(** ## Checking edges in the caller

    To use the ordinary control table, we mark each direct
    call with an opcode that has a fallthrough edge. Only
    the table builder sees this marker. We always read the
    target from the original instruction, and the runner
    executes the original file. *)

Definition marker := ins0 "call" [plt "direct.call"].

Definition marked l :=
  match direct_target l with Some _ => marker | None => l end.

Definition rows file := map marked (code file).

Definition transfer file proc pc k op :=
  match call_site file pc with
  | Some name =>
      match resolve file name with
      | Some _ => if ready_call (depth proc) k then Some (after_call (depth proc) k) else None
      | None => None
      end
  | None => scalar_transfer (depth proc) pc k op
  end.

Definition table rounds file proc :=
  infer_table rounds (rows file) (entry proc) starts weaker (transfer file proc) common.

Definition checked_entry rounds limit file proc :=
  String.prefix "pizlonatedFIP" (entry proc) &&
  (24 <=? depth proc)%Z && (depth proc <=? limit)%Z &&
  (depth proc mod 16 =? 8)%Z &&
  check_control (rows file) (entry proc) starts weaker (transfer file proc)
    (table rounds file proc).

Definition checked_file rounds limit file :=
  unique_labels (code file) && forallb (checked_entry rounds limit file) (catalogue file).

Lemma checked_frame rounds limit file proc :
  checked_file rounds limit file = true -> In proc (catalogue file) ->
  (24 <= depth proc <= limit)%Z /\ (depth proc mod 16 = 8)%Z /\
  check_control (rows file) (entry proc) starts weaker (transfer file proc)
    (table rounds file proc) = true.
Proof.
  unfold checked_file. rewrite andb_true_iff, forallb_forall.
  intros [_ Accepted] Here. specialize (Accepted _ Here).
  unfold checked_entry in Accepted. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq in Accepted.
  tauto.
Qed.

Lemma marked_label code0 name :
  label_pc (map marked code0) name = label_pc code0 name.
Proof.
  induction code0 as [|l tail IH]; [reflexivity|].
  cbn [map label_pc]. rewrite IH.
  destruct l as [| |m z args|]; try reflexivity.
  unfold marked. destruct (direct_target _); reflexivity.
Qed.

Lemma marked_next file pc dst :
  next_pc (rows file) pc dst = next_pc (code file) pc dst.
Proof. destruct dst; [apply marked_label|reflexivity]. Qed.

(** ## Reading a certificate

    A table entry records the facts for a visit to a line.
    We recover the permissions for that line and every
    possible successor, whether or not a step succeeds. *)

Definition verified rounds file proc pc k :=
  certified_line (rows file) weaker (transfer file proc) (table rounds file proc) pc k = true.

Definition extends_to rounds file proc k next :=
  exists post, weaker k post = true /\ verified rounds file proc next post.

Lemma checked_next rounds limit file proc k target next :
  checked_file rounds limit file = true -> In proc (catalogue file) ->
  checked_edge weaker (table rounds file proc) k target = true ->
  target = Some next -> extends_to rounds file proc k next.
Proof.
  intros Checked Present Edge ->.
  destruct (edge_accepted _ _ _ _ Edge) as (post & At & Weaker).
  exists post. split; [exact Weaker|].
  destruct (checked_frame _ _ _ _ Checked Present) as (_ & _ & Control).
  exact (certified_at _ _ _ _ _ _ _ _ Control At).
Qed.

Lemma verified_entry rounds limit file proc pc :
  checked_file rounds limit file = true -> In proc (catalogue file) ->
  label_pc (code file) (entry proc) = Some pc ->
  extends_to rounds file proc starts pc.
Proof.
  intros Checked Present Entry.
  destruct (checked_frame _ _ _ _ Checked Present) as (_ & _ & Control).
  unfold check_control in Control. rewrite !andb_true_iff in Control.
  eapply checked_next; [exact Checked|exact Present|exact (proj2 (proj1 Control))|].
  unfold rows. now rewrite marked_label.
Qed.

Lemma verified_label rounds limit file proc pc k name :
  checked_file rounds limit file = true -> In proc (catalogue file) ->
  verified rounds file proc pc k ->
  nth_error (code file) pc = Some (Label (LSym name)) ->
  extends_to rounds file proc k (S pc).
Proof.
  intros Checked Present Proof At.
  apply (checked_next _ _ _ _ _ (Some (S pc)) _ Checked Present); [|reflexivity].
  eapply certified_label; [exact Proof|]. unfold rows. rewrite nth_error_map, At. reflexivity.
Qed.

Lemma verified_call rounds limit file proc pc k l name :
  checked_file rounds limit file = true -> In proc (catalogue file) ->
  verified rounds file proc pc k ->
  nth_error (code file) pc = Some l -> direct_target l = Some name ->
  exists callee, resolve file name = Some callee /\ ready_call (depth proc) k = true /\
    extends_to rounds file proc (after_call (depth proc) k) (S pc).
Proof.
  intros Checked Present Proof At Direct.
  assert (Mark : nth_error (rows file) pc = Some marker).
  { unfold rows. rewrite nth_error_map, At. cbn [option_map]. unfold marked. now rewrite Direct. }
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Proof Mark)
    as (op & post & Decode & Accepted & Edges).
  change (Some (Invoke "direct.call") = Some op) in Decode. injection Decode as <-.
  unfold transfer, call_site in Accepted. rewrite At, Direct in Accepted.
  destruct (resolve file name) as [callee|] eqn:Found; [|discriminate].
  destruct (ready_call _ _) eqn:Ready; [|discriminate].
  injection Accepted as <-. exists callee. split; [reflexivity|]. split; [reflexivity|].
  eapply checked_next; [exact Checked|exact Present|exact (Edges None (or_introl eq_refl))|].
  reflexivity.
Qed.

Lemma verified_ordinary rounds limit file proc pc k name suffix args :
  checked_file rounds limit file = true -> In proc (catalogue file) ->
  verified rounds file proc pc k ->
  nth_error (code file) pc = Some (Ins name suffix args) ->
  direct_target (Ins name suffix args) = None ->
  exists op post,
    audit_decode (Ins name suffix args) = Some op /\
    scalar_transfer (depth proc) pc k op = Some post /\
    forall dst next, In dst (successors op) -> next_pc (code file) pc dst = Some next ->
      extends_to rounds file proc post next.
Proof.
  intros Checked Present Proof At Ordinary.
  assert (Mark : nth_error (rows file) pc = Some (Ins name suffix args)).
  { unfold rows. rewrite nth_error_map, At. cbn [option_map]. unfold marked. now rewrite Ordinary. }
  destruct (certified_instruction _ _ _ _ _ _ _ _ _ Proof Mark)
    as (op & post & Decode & Accepted & Edges).
  unfold transfer, call_site in Accepted. rewrite At, Ordinary in Accepted.
  exists op,post. split; [exact Decode|]. split; [exact Accepted|].
  intros dst next Allowed Next.
  eapply checked_next; [exact Checked|exact Present|exact (Edges _ Allowed)|].
  now rewrite marked_next.
Qed.
