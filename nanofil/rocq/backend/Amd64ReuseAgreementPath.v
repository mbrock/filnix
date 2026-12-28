(** We prove properties of a procedure trace by following
    the emitted instructions in segments. A segment can skip
    the store and load after a failed [[check]]. We keep the
    branch target and the exact register state until execution
    reaches the reporter. *)

From Stdlib Require Import String ZArith List Bool.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure.
Import ListNotations.
Local Open Scope Z_scope.

(** ## Projecting the trace

    We mark the instructions whose operands matter. The
    projection keeps those instructions and the values of
    one register just before they ran. An unmarked prefix
    leaves the projection of the remaining execution intact. *)

Section Projection.
Variable code : list line.
Variable mark : line -> bool.
Variable r : gpr.

Fixpoint projected s (trace : procedure_trace) : list (line * Z) :=
  match trace with
  | [] => []
  | (i,t) :: rest =>
      let tail := projected t rest in
      match nth_error code (Z.to_nat i) with
      | Some l => if mark l then (l,get_reg S64 r s) :: tail else tail
      | None => tail
      end
  end.

Variable rt : linkage.
Variable post : procedure_exit -> machine -> list (line * Z) -> Prop.

Definition observed s (result : procedure_result) :=
  match result with
  | Some (why,t,trace) => post why t (projected s trace)
  | None => False
  end.

(** The index counts lines in the complete piece, even
    when a branch skips several of them. *)
Fixpoint from_line (hs : nat -> havoc) (i : nat) : nat -> havoc :=
  match i with O => hs | S j => fun k => from_line hs j (S k) end.

Local Lemma tail_line (ls : list line) i l :
  nth_error ls i = Some l -> skipn i ls = l :: skipn (S i) ls.
Proof.
  revert ls. induction i as [|i IH]; intros [|a ls]; try discriminate.
  - intro E. injection E as ->. reflexivity.
  - apply IH.
Qed.

Definition tail_run (hs : nat -> havoc) (i : nat) target s :=
  run_from rt (from_line hs i) (skipn i code) (Z.of_nat i) target s.

Definition quiet_step hs (i : nat) target s :=
  match nth_error code i with
  | None => None
  | Some l =>
      match target with
      | Some label => Some (seek label l, s)
      | None =>
          match procedure_step rt (from_line hs i O) l s with
          | Some (Continue dst,t) => if mark l then None else Some (dst,t)
          | _ => None
          end
      end
  end.

Lemma quiet_step_ok hs i target s dst t :
  quiet_step hs i target s = Some (dst,t) ->
  observed t (tail_run hs (S i) dst t) ->
  observed s (tail_run hs i target s).
Proof.
  unfold quiet_step, tail_run.
  destruct (nth_error code i) as [l|] eqn:At; [|intro H; discriminate H].
  rewrite (tail_line _ _ _ At), Nat2Z.inj_succ.
  cbn [run_from]. destruct target as [label|].
  - intro Step. injection Step as <- <-. exact (fun H => H).
  - destruct l as [[|label]|m|op suffix args|d]; try (intro H; discriminate H).
    + cbn [procedure_step flow_step Amd64Checks.check_step Amd64Flow.extra_step].
      destruct (mark (Label (LSym label))); [intro H; discriminate H|].
      intro Step. injection Step as <- <-. exact (fun H => H).
    + destruct (procedure_step _ _ _ _) as [[[next|exit] u]|]; try (intro H; discriminate H).
      destruct (mark (Ins op suffix args)) eqn:No; [intro H; discriminate H|].
      intro Step. injection Step as -> ->.
      cbn [from_line]. unfold Z.succ. cbn [Amd64Procedure.record_instruction].
      destruct (run_from _ _ _ _ _ _) as [[[why final] trace]|]; [|exact (fun H => H)].
      cbn [observed projected]. rewrite Nat2Z.id, At, No. exact (fun H => H).
Qed.

(** ## Crossing several lines

    The segment ends after a fixed number of lines. If the
    instructions fall through or jump as expected, the caller
    can continue with the state at the next line. *)

Fixpoint segment hs n i target s :=
  match n with
  | O => Some (target,s)
  | S k =>
      match quiet_step hs i target s with
      | Some (dst,t) => segment hs k (S i) dst t
      | None => None
      end
  end.

Lemma through hs n i target s dst t :
  segment hs n i target s = Some (dst,t) ->
  observed t (tail_run hs (n+i)%nat dst t) ->
  observed s (tail_run hs i target s).
Proof.
  revert i target s. induction n as [|n IH]; intros i target s H.
  - injection H as -> ->. exact (fun G => G).
  - cbn [segment] in H.
    destruct (quiet_step hs i target s) as [[d u]|] eqn:Step; [|discriminate H].
    rewrite Nat.add_succ_l, <- Nat.add_succ_r.
    intro Rest. exact (quiet_step_ok _ _ _ _ _ _ Step (IH _ _ _ H Rest)).
Qed.

Definition after hs n i target s :=
  match segment hs n i target s with Some (_,t) => t | None => s end.

Definition arrives hs n i target s dst :=
  match segment hs n i target s with Some (d,_) => d = dst | None => False end.

Lemma arrive hs n i target s dst :
  arrives hs n i target s dst ->
  observed (after hs n i target s) (tail_run hs (n+i)%nat dst (after hs n i target s)) ->
  observed s (tail_run hs i target s).
Proof.
  unfold arrives, after. destruct (segment hs n i target s) as [[d u]|] eqn:Step.
  - intros <-. exact (through _ _ _ _ _ _ _ Step).
  - intro H. contradiction.
Qed.

End Projection.

(** A register move copies a word unchanged when we already
    know it is in range. Keeping the original value here lets
    us compute the rest of the state with a symbolic address. *)
Definition raw_reg r v s :=
  mkMachineState (fun x => if gpr_eqb x r then v else regs s x)
    (flags s) (bytes s) (mapped s) (x87 s) (xmm_bits s).

Lemma move_raw src dst v s :
  regs s src = v -> 0 <= v < size_modulus S64 ->
  set_reg S64 dst (get_reg S64 src s) s = raw_reg dst v s.
Proof.
  intros Reg Range. unfold set_reg, raw_reg, get_reg. cbn [merge_reg].
  now rewrite Reg, wrap_wrap, wrap_small.
Qed.
