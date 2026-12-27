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

Fixpoint run_body fuel file rt (link : continuation) h (invoke : runner) pc v :=
  match fuel with
  | O => None
  | S k =>
      match nth_error (code file) pc with
      | Some (Label (LSym _)) => run_body k file rt link h invoke (S pc) v
      | Some (Ins name suffix args as l) =>
          match direct_target l with
          | Some target =>
              if accessible S64 (push_at v) v then
                match invoke target (pushed v (link pc)) with
                | Some (addr,t) =>
                    if Z.eqb addr (wrap S64 (link pc))
                    then run_body k file rt link h invoke (S pc) t
                    else None
                | None => None
                end
              else None
          | None =>
              match procedure_step rt h l v with
              | Some (Continue dst,t) =>
                  match next_pc (code file) pc dst with
                  | Some next => run_body k file rt link h invoke next t
                  | None => None
                  end
              | Some (Stop (Returned addr),t) => Some (addr,t)
              | _ => None
              end
          end
      | _ => None
      end
  end.

Lemma run_body_sound file rt link h invoke (calls : returns) start s target t :
  (forall name u addr r, invoke name u = Some (addr,r) -> calls name u addr r) ->
  forall fuel pc v, visits file rt link calls start s pc v ->
  run_body fuel file rt link h invoke pc v = Some (target,t) ->
  finishes file rt link calls start s target t.
Proof.
  intros Calls fuel. induction fuel as [|k IH]; intros pc v Seen Run; [discriminate|].
  cbn [run_body] in Run.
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

Fixpoint run_file fuel file rt link h height : runner :=
  match height with
  | O => fun _ _ => None
  | S n => fun name s =>
      match label_pc (code file) name with
      | Some pc => run_body fuel file rt link h (run_file fuel file rt link h n) pc s
      | None => None
      end
  end.

Theorem run_file_sound fuel file rt link h height :
  forall start s target t,
    run_file fuel file rt link h height start s = Some (target,t) ->
    execution file rt link height start s target t.
Proof.
  induction height as [|n IH]; intros start s target t Run; [discriminate|].
  cbn [run_file] in Run.
  destruct (label_pc _ _) as [pc|] eqn:Entry; [|discriminate].
  apply (run_body_sound file rt link h _ _ start s target t IH fuel pc s); [now constructor|exact Run].
Qed.
