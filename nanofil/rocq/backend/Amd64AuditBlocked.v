(** A missing result from the procedure runner can
    mean that it exhausted its fuel or that it reached
    an instruction with no successor. We locate the
    first instruction whose machine step is undefined.

    When the search gives a position, we prove the
    machine really arrived there and cannot complete
    the run with any amount of fuel. To identify a
    particular memory fault we can then apply the
    permission theorem for that instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Labels Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64LoopAttempt.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Looking for a blocked instruction

    The runner can cross a label without consuming
    a choice of flags. We keep the instruction count
    separate from the position in the file, including
    after backward branches. *)

Fixpoint blocked_at fuel rt (hs : nat -> nat -> havoc) code tick pc v :=
  match fuel with
  | O => None
  | S k =>
      match nth_error code pc with
      | Some (Label (LSym _)) => blocked_at k rt hs code tick (S pc) v
      | Some (Ins _ _ _ as l) =>
          match procedure_step rt (hs tick pc) l v with
          | None => Some (tick,pc)
          | Some (Stop _,_) => None
          | Some (Continue dst,t) =>
              match next_pc code pc dst with
              | Some next => blocked_at k rt hs code (S tick) next t
              | None => None
              end
          end
      | _ => None
      end
  end.

Definition first_blocked fuel rt hs entry code s :=
  if unique_labels code then
    match label_pc code entry with
    | Some pc => blocked_at fuel rt hs code 0 pc s
    | None => None
    end
  else None.

Definition blocked_instruction rt hs entry code s tick pc :=
  exists v op suffix args,
    arrives rt hs entry code s tick pc v /\
    nth_error code pc = Some (Ins op suffix args) /\
    procedure_step rt (hs tick pc) (Ins op suffix args) v = None.

Lemma blocked_arrival fuel rt hs entry code s tick pc v n last :
  arrives rt hs entry code s tick pc v ->
  blocked_at fuel rt hs code tick pc v = Some (n,last) ->
  blocked_instruction rt hs entry code s n last.
Proof.
  revert tick pc v. induction fuel as [|fuel IH]; intros tick pc v Seen; [discriminate|].
  cbn [blocked_at]. destruct (nth_error code pc) as [l|] eqn:At; [|discriminate].
  destruct l as [[|name]|fixed|op suffix args|dir]; try discriminate.
  - exact (IH _ _ _ (ArriveLabel _ _ _ _ _ _ _ _ _ Seen At)).
  - destruct (procedure_step rt _ _ _) as [[[dst|why] t]|] eqn:Step; [|discriminate|].
    + destruct (next_pc code pc dst) as [next|] eqn:Next; [|discriminate].
      exact (IH _ _ _ (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen At Step Next)).
    + intro Found. injection Found as <- <-.
      exists v,op,suffix,args. exact (conj Seen (conj At Step)).
Qed.

(** ## Changing the fuel supply

    A shorter run might stop before this instruction.
    A longer run still has to take the very same step.
    Neither can produce a completed trace. *)

Lemma blocked_no_result fuel rt hs code tick pc v n last :
  blocked_at fuel rt hs code tick pc v = Some (n,last) ->
  forall budget, run_at budget rt hs code tick pc v = None.
Proof.
  revert tick pc v. induction fuel as [|fuel IH]; intros tick pc v; [discriminate|].
  intros Found [|budget]; [reflexivity|]. cbn [blocked_at] in Found. cbn [run_at].
  destruct (nth_error code pc) as [l|] eqn:At; [|discriminate].
  destruct l as [[|name]|fixed|op suffix args|dir]; try discriminate.
  - exact (IH _ _ _ Found budget).
  - destruct (procedure_step rt _ _ _) as [[[dst|why] t]|] eqn:Step;
      [|discriminate|reflexivity].
    destruct (next_pc code pc dst) as [next|] eqn:Next; [|discriminate].
    cbn [next_tick]. rewrite (IH _ _ _ Found budget). reflexivity.
Qed.

Theorem first_blocked_sound fuel rt hs entry code s n pc :
  first_blocked fuel rt hs entry code s = Some (n,pc) ->
  blocked_instruction rt hs entry code s n pc /\
  forall budget, run_loop budget rt hs entry code s = None.
Proof.
  unfold first_blocked, run_loop. destruct (unique_labels code); [|discriminate].
  destruct (label_pc code entry) as [start|] eqn:Begin; [|discriminate].
  intro Found. split.
  - exact (blocked_arrival _ _ _ _ _ _ _ _ _ _ _ (ArriveEntry _ _ _ _ _ _ Begin) Found).
  - exact (blocked_no_result _ _ _ _ _ _ _ _ _ Found).
Qed.
