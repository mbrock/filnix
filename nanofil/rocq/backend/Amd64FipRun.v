(** We run examples of direct calls in Gallina. The runner
    uses a fixed choice for undefined flags and a separate
    instruction budget for each activation. A successful
    return witnesses an execution in the more general model.

    The safety theorem does not depend on the runner. It
    also covers different flag choices on different visits
    to one instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Step
  Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64FipStack Amd64FipPush
  Amd64FipCheck Amd64FipModel.
Import ListNotations.
Local Open Scope nat_scope.

(** ## Running the caller

    A direct call enters the target only if all eight bytes
    of the continuation word are mapped. We resume at the next
    instruction only if the return supplies its address. *)

Definition runner := string -> machine -> option (Z * machine).

(** We can replace the evaluator at a given line with a
    simpler expression. This helps when an operand is a
    variable. The replacement must agree with the machine
    semantics on every state at that line. *)

Definition evaluator := nat -> line -> machine -> option (procedure_action * machine).

Fixpoint run_body_with (eval : evaluator) fuel file (link : continuation) (invoke : runner) pc v :=
  match fuel with
  | O => None
  | S k =>
      match nth_error (code file) pc with
      | Some (Label (LSym _)) => run_body_with eval k file link invoke (S pc) v
      | Some (Ins name suffix args as l) =>
          match direct_target l with
          | Some target =>
              if accessible S64 (push_at v) v then
                match invoke target (pushed v (link pc)) with
                | Some (addr,t) =>
                    if Z.eqb addr (wrap S64 (link pc))
                    then run_body_with eval k file link invoke (S pc) t
                    else None
                | None => None
                end
              else None
          | None =>
              match eval pc l v with
              | Some (Continue dst,t) =>
                  match next_pc (code file) pc dst with
                  | Some next => run_body_with eval k file link invoke next t
                  | None => None
                  end
              | Some (Stop (Returned addr),t) => Some (addr,t)
              | _ => None
              end
          end
      | _ => None
      end
  end.

Definition run_body fuel file rt link h :=
  run_body_with (fun _ => procedure_step rt h) fuel file link.

Definition agree_at file (f g : evaluator) :=
  forall pc l v, nth_error (code file) pc = Some l -> f pc l v = g pc l v.

Lemma run_body_agree file link f g (a b : runner) :
  agree_at file f g -> (forall name s, a name s = b name s) ->
  forall fuel pc v, run_body_with f fuel file link a pc v = run_body_with g fuel file link b pc v.
Proof.
  intros Same Calls fuel. induction fuel as [|k IH]; intros pc v; [reflexivity|].
  cbn [run_body_with].
  destruct (nth_error _ _) as [[[|symbol]| |name suffix args|]|] eqn:At; try reflexivity.
  - apply IH.
  - destruct (direct_target _) as [callee|].
    + destruct (accessible _ _ _); [|reflexivity].
      rewrite Calls. destruct (b _ _) as [[target t]|]; [|reflexivity].
      destruct (Z.eqb _ _); [apply IH|reflexivity].
    + rewrite (Same _ _ _ At).
      destruct (g _ _ _) as [[[dst|why] t]|]; try reflexivity.
      destruct (next_pc _ _ _); [apply IH|reflexivity].
Qed.

Lemma run_body_sound file rt link h invoke (calls : returns) start s target t :
  (forall name u addr r, invoke name u = Some (addr,r) -> calls name u addr r) ->
  forall fuel pc v, visits file rt link calls start s pc v ->
  run_body fuel file rt link h invoke pc v = Some (target,t) ->
  finishes file rt link calls start s target t.
Proof.
  intros Calls fuel. induction fuel as [|k IH]; intros pc v Seen Run; [discriminate|].
  cbn [run_body run_body_with] in Run.
  destruct (nth_error _ _) as [[[|symbol]| |name suffix args|]|] eqn:At; try discriminate.
  - eapply IH; [eapply VisitLabel; eassumption|exact Run].
  - destruct (direct_target _) as [callee|] eqn:Direct.
    + destruct (accessible _ _ _) eqn:Mapped; [|discriminate].
      destruct (invoke _ _) as [[addr u]|] eqn:Done; [|discriminate].
      destruct (Z.eqb _ _); [|discriminate].
      eapply IH; [|exact Run]. eapply VisitCall; [exact Seen|exact At|exact Direct|exact Mapped| |].
      * exact (Calls _ _ _ _ Done).
      * intros _. reflexivity.
    + destruct (procedure_step _ _ _ _) as [[action u]|] eqn:Step; [|discriminate].
      destruct action as [dst|[addr| |]]; try discriminate.
      * destruct (next_pc _ _ _) as [next|] eqn:Next; [|discriminate].
        eapply IH; [|exact Run]. eapply VisitInstruction; eassumption.
      * injection Run as <- <-. exists pc,v,name,suffix,args,h.
        exact (conj Seen (conj At (conj Direct Step))).
Qed.

(** ## Calling other functions in the file

    Each recursive invocation uses a smaller height. The
    parent keeps its own remaining instruction budget and
    can issue another call after the child returns. *)

Fixpoint run_file_with eval fuel file link height : runner :=
  match height with
  | O => fun _ _ => None
  | S n => fun name s =>
      match label_pc (code file) name with
      | Some pc => run_body_with eval fuel file link (run_file_with eval fuel file link n) pc s
      | None => None
      end
  end.

Definition run_file fuel file rt link h :=
  run_file_with (fun _ => procedure_step rt h) fuel file link.

Theorem run_file_agree fuel file link f g :
  agree_at file f g ->
  forall height name s,
    run_file_with f fuel file link height name s = run_file_with g fuel file link height name s.
Proof.
  intro Same. induction height as [|n IH]; intros name s; [reflexivity|].
  cbn [run_file_with]. destruct (label_pc _ _); [|reflexivity].
  now apply run_body_agree.
Qed.

Theorem run_file_sound fuel file rt link h height :
  forall start s target t,
    run_file fuel file rt link h height start s = Some (target,t) ->
    execution file rt link height start s target t.
Proof.
  induction height as [|n IH]; intros start s target t Run; [discriminate|].
  cbn [run_file run_file_with] in Run.
  destruct (label_pc _ _) as [pc|] eqn:Entry; [|discriminate].
  apply (run_body_sound file rt link h _ _ start s target t IH fuel pc s); [now constructor|exact Run].
Qed.
