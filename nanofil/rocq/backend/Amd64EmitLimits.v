(** A table cannot certify a line that the checker cannot
    decode. We follow the ordinary checker's fallthrough edges
    to a direct call in the output of the allocated compiler.
    The separate call checker accepts that same file. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Step Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt Amd64AuditDecode
  Amd64AuditTable Amd64AuditCompiler Amd64FipPairs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition through l :=
  match l with
  | Label (LSym _) => true
  | Ins _ _ _ =>
      match audit_decode l with
      | Some op => existsb (fun dst => match dst with None => true | Some _ => false end) (successors op)
      | None => false
      end
  | _ => false
  end.

Fixpoint bad_path code pc distance :=
  match nth_error code pc with
  | Some l =>
      match distance with
      | O => match l with Ins _ _ _ => match audit_decode l with None => true | _ => false end | _ => false end
      | S d => through l && bad_path code (S pc) d
      end
  | None => false
  end.

Lemma impossible {A : Type} code entry (start : A) weak step table pc n :
  check_control code entry start weak step table = true ->
  (exists pre, nth_error table pc = Some (Some pre)) ->
  bad_path code pc n = true -> False.
Proof.
  intros OK. revert pc. induction n as [|n IH]; intros pc [pre Slot] Bad;
    pose proof (certified_at _ _ _ _ _ _ _ _ OK Slot) as Line;
    cbn [bad_path] in Bad;
    destruct (nth_error code pc) as [l|] eqn:Here; try discriminate.
  - destruct l as [lit| |name suffix args|]; try discriminate.
    destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line Here) as (op & post & Decode & _).
    rewrite Decode in Bad. discriminate.
  - apply andb_true_iff in Bad as [Thru Bad].
    apply (IH (S pc)); [|exact Bad].
    assert (Edge : exists post, checked_edge weak table post (Some (S pc)) = true).
    { destruct l as [lit| |name suffix args|]; try discriminate.
      - destruct lit; try discriminate. exists pre. eapply certified_label; eauto.
      - destruct (certified_instruction _ _ _ _ _ _ _ _ _ Line Here)
          as (op & post & Decode & _ & Edges).
        cbn [through] in Thru. rewrite Decode in Thru.
        apply existsb_exists in Thru as ([dst|] & InList & Yes); [discriminate|].
        exists post. exact (Edges None InList). }
    destruct Edge as [post Edge].
    destruct (edge_accepted _ _ _ _ Edge) as (next & At & _). now exists next.
Qed.

(** ## A call between two compiled functions

    The caller passes a pointer to a setter and reads it back.
    Every table for the ordinary checker must account for the
    call before it can justify the subsequent load. *)

Definition listing :=
  match compile_pair read_after_ir with
  | Some (_,outputs,_) => output_lines outputs
  | None => []
  end.

Definition observation code entry :=
  (label_pc code entry, bad_path code 141 20, nth_error code 161).

Definition expected :=
  (Some 141, true,
    Some (Ins "call"%string None [OSym (ELit (LSym "pizlonatedFIP1065_set_value"%string))])).

Example caller_path : observation listing read_after_name = expected.
Proof. vm_compute. reflexivity. Qed.

Lemma refuses {A : Type} code entry (start : A) weak step table :
  observation code entry = expected ->
  check_control code entry start weak step table = false.
Proof.
  unfold observation, expected. intro Obs. injection Obs as Here Blocked _.
  destruct (check_control code entry start weak step table) eqn:OK; [|reflexivity].
  exfalso. eapply (impossible _ _ _ _ _ _ 141 20 OK); [|exact Blocked].
  unfold check_control in OK. rewrite !andb_true_iff, Here in OK.
  destruct OK as [[_ Edge] _].
  destruct (edge_accepted _ _ _ _ Edge) as (pre & Slot & _). now exists pre.
Qed.

Theorem no_ordinary_table {A : Type} (start : A) weak step table :
  check_control listing read_after_name start weak step table = false.
Proof. exact (refuses _ _ _ _ _ _ caller_path). Qed.
