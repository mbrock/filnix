(** We start at an actual visit to a [[check]] and
    follow its decision to the next instruction in
    the procedure. The machine can reach either the
    guarded operation or the failure block.

    Each instruction consumes its own choice of
    undefined flags. A taken branch leaves the
    remaining instructions of the check unexecuted. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Asm Layout EmitInst Amd64Machine Amd64Step Amd64Checks
  Amd64Flow Amd64Procedure Amd64ProcedureFlow Amd64ProcedureLoop Amd64Guarded
  Amd64LoopGuard Amd64LoopAttempt.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Executing an instruction sequence

    We relate the runner for checks to the program
    counter of the complete procedure. Falling through
    a sequence advances by its length. A branch instead
    looks up a label in the entire file. *)

Lemma arrived_check_step rt h l s dst t :
  shared_line l -> check_step h l s = Some (dst,t) ->
  procedure_step rt h l s = Some (Continue dst,t).
Proof.
  intros Shared Check. rewrite Shared. unfold flow_step. now rewrite Check.
Qed.

Lemma check_arrives rt hs entry code s n pc u body dst v next :
  arrives rt hs entry code s n pc u ->
  placed_at code pc body ->
  Forall instruction_only body -> Forall shared_line body ->
  run_check (flags_from hs n pc) body u = Some (dst,v) ->
  resume_pc code (pc + List.length body) dst = Some next ->
  exists k,
    n <= k <= n + List.length body /\
    (dst = None -> k = n + List.length body) /\
    (dst <> None -> n < k) /\
    arrives rt hs entry code s k next v.
Proof.
  intros Seen Here Inst. revert n pc u Seen Here.
  induction Inst as [|l body Insn Rest IH]; intros n pc u Seen Here Shared Run Next.
  - cbn [run_check] in Run. injection Run as <- <-.
    cbn [resume_pc List.length] in Next. rewrite Nat.add_0_r in Next.
    injection Next as <-. exists n. split; [cbn; lia|].
    split; [cbn; lia|]. split; [contradiction|exact Seen].
  - apply Forall_cons_iff in Shared as (Shared & More).
    destruct (placed_tail _ _ _ _ Here) as (Line & Tail).
    destruct l as [| |op suffix args|]; try contradiction.
    cbn [run_check flags_from] in Run.
    destruct (check_step _ _ _) as [[[name|] t]|] eqn:Step; [| |discriminate].
    + injection Run as <- <-.
      exists (S n). split; [cbn; lia|]. split; [discriminate|]. split; [lia|].
      exact (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen Line
               (arrived_check_step _ _ _ _ _ _ Shared Step) Next).
    + pose proof (ArriveNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seen Line
                   (arrived_check_step _ _ _ _ _ _ Shared Step) eq_refl) as Following.
      cbn [List.length] in Next. rewrite Nat.add_succ_r, <- Nat.add_succ_l in Next.
      destruct (IH _ _ _ Following Tail More Run Next) as (k & Length & Fall & Jump & Last).
      exists k. cbn [List.length]. split; [lia|]. split; [intro Passed; specialize (Fall Passed); lia|].
      split; [lia|exact Last].
Qed.

(** ## Following the decision

    A prediction for every choice of flags applies
    in particular to the choices on this visit. We
    recover the check's effect on the registers and
    memory at the actual destination. *)

Theorem guard_arrives rt hs entry code s n pc u cx side width need al target pass fail :
  let body := guard_lines cx side width need al in
  arrives rt hs entry code s n pc u ->
  placed_at code pc body ->
  decides body u target pass ->
  label_pc code target = Some fail ->
  exists k v, check_keeps u v /\
    (if pass then k = n + List.length body else n < k <= n + List.length body) /\
    arrives rt hs entry code s k (if pass then pc + List.length body else fail) v.
Proof.
  intros body Seen Here Decision Failure.
  destruct (Decision (flags_from hs n pc)) as (v & Run & Kept).
  assert (Next : resume_pc code (pc + List.length body) (if pass then None else Some target)
                   = Some (if pass then pc + List.length body else fail)).
  { destruct pass; [reflexivity|exact Failure]. }
  destruct (check_arrives _ _ _ _ _ _ _ _ _ _ _ _ Seen Here
              (guard_instructions _ _ _ _ _) (shared_guard _ _ _ _ _) Run Next)
    as (k & Length & Fall & Jump & Last).
  exists k,v. split; [exact Kept|]. split; [|exact Last].
  destruct pass; [exact (Fall eq_refl)|]. split; [apply Jump; discriminate|lia].
Qed.
