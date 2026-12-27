(** We run a procedure in a complete assembly file.
    Ordinary instructions take the same steps as in the
    single procedure model. A direct call stores the return
    address and enters the target with the new stack.

    We start with an arbitrary relation for the callee's
    returns. We then define that relation by running the
    callee in the same file. Each ordinary step can choose
    its own values for undefined flags. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64AuditWorld
  Amd64FipStack Amd64FipPush Amd64FipCheck.
Import ListNotations.
Local Open Scope nat_scope.

(** ## A visit inside one activation

    The linker gives the address of the continuation for
    each call site. If a callee returns to a different
    address, we allow control to proceed at any line.
    The return proof will rule out this case. *)

Definition returns := string -> machine -> Z -> machine -> Prop.
Definition continuation := nat -> Z.

Inductive visits (file : assembly) (rt : linkage) (link : continuation)
    (calls : returns) (start : string) (s : machine) : nat -> machine -> Prop :=
| VisitEntry pc :
    label_pc (code file) start = Some pc ->
    visits file rt link calls start s pc s
| VisitLabel pc v name :
    visits file rt link calls start s pc v ->
    nth_error (code file) pc = Some (Label (LSym name)) ->
    visits file rt link calls start s (S pc) v
| VisitInstruction pc v name suffix args h dst t next :
    visits file rt link calls start s pc v ->
    nth_error (code file) pc = Some (Ins name suffix args) ->
    direct_target (Ins name suffix args) = None ->
    procedure_step rt h (Ins name suffix args) v = Some (Continue dst,t) ->
    next_pc (code file) pc dst = Some next ->
    visits file rt link calls start s next t
| VisitCall pc v l name target t next :
    visits file rt link calls start s pc v ->
    nth_error (code file) pc = Some l -> direct_target l = Some name ->
    accessible S64 (push_at v) v = true ->
    calls name (pushed v (link pc)) target t ->
    (target = wrap S64 (link pc) -> next = S pc) ->
    visits file rt link calls start s next t.

Definition finishes file rt link calls start s target t :=
  exists pc v name suffix args h,
    visits file rt link calls start s pc v /\
    nth_error (code file) pc = Some (Ins name suffix args) /\
    direct_target (Ins name suffix args) = None /\
    procedure_step rt h (Ins name suffix args) v = Some (Stop (Returned target),t).

(** ## Nested calls

    The index bounds the number of active procedures in
    the call tree. A loop can run arbitrarily often with
    a fixed index. A successful child return is necessary
    only to visit a later line in the suspended caller. *)

Fixpoint execution file rt link (height : nat) : returns :=
  match height with
  | O => fun _ _ _ _ => False
  | S n => finishes file rt link (execution file rt link n)
  end.

Inductive reached file rt link :
    nat -> string -> machine -> string -> machine -> nat -> machine -> Prop :=
| AtLevel n start s pc v :
    visits file rt link (execution file rt link n) start s pc v ->
    reached file rt link (S n) start s start s pc v
| InCallee n start s pc v l name inside u next t :
    visits file rt link (execution file rt link n) start s pc v ->
    nth_error (code file) pc = Some l -> direct_target l = Some name ->
    accessible S64 (push_at v) v = true ->
    reached file rt link n name (pushed v (link pc)) inside u next t ->
    reached file rt link (S n) start s inside u next t.

(** ## A contract for callee returns

    We keep the caller's heap and replace the initial
    machine by the machine just after the push. The callee
    must restore its stack and saved registers and preserve
    every suspended frame. *)

Definition enter w s := World s (objects w) (read_only w) (authority w).

Definition honours area n file rt w (calls : returns) :=
  forall name proc s target t, resolve file name = Some proc ->
    reserved area (depth proc) n (enter w s) -> stack_poll area (enter w s) rt ->
    calls name s target t -> call_result area (depth proc) (enter w s) target t.

Lemma reenter w s u : enter (enter w s) u = enter w u.
Proof. reflexivity. Qed.

Theorem execution_unfold file rt link n :
  execution file rt link (S n) = finishes file rt link (execution file rt link n).
Proof. reflexivity. Qed.
