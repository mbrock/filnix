(** One caller invokes two implementations of send. The first returns
    its integer argument. The second calls the unnamed service and
    returns its status. Both resume at the same return instruction. *)
From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine IRNotation.
From Backend Require Import OpenIR LinkedIR ReplayWitness ServiceControl ServiceBoundaryControl.
From Backend Require ServiceDelivery ServiceBoundary ExitHistory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition caller := ir_fn{ "export" "caller"(P %"p", W %"x") -> (RClass W) {
  @"entry": call %"r" : W = $"send"(P %"p", W %"x") => ret %"r"
} }.
Definition source := mkEnvironment [IFunc caller] [] free_res None [4096].
Definition here := mkConfig (mkFrame caller (fr_env initial) [] None
  (Exec (site_label site) [Call (site_result site) (Global (site_name site)) (site_args site)] (site_jump site))) [] heap (-2).
Definition bound n := put (TAtom "r") (WInt n) (fr_env initial).
Definition plain := ir_fn{ "export" "send"(P %"p", W %"x") -> (RClass W) {
  @"entry": => ret %"x"
} }.
Definition dst := mkEnvironment [IFunc plain] [] free_res None [4096].
Definition simple : links := fun _ n => if name_eqb n (fn_name plain) then Some (dst,plain) else None.

Example ordinary : Gimso.ir_runs (E_link_roots [root] simple) source here (resume_external here site (bound 13) heap) /\
  final source (resume_external here site (bound 13) heap) (Ret (WInt 13)).
Proof.
  split; [|reflexivity]. apply rt_step.
  eapply open_return with (xs:=[fn;WInt 13]) (o:=Ret (WInt 13)); [left; repeat split|reflexivity| |reflexivity].
  refine (compiled_return_roots [root] simple source site _ _ _ _ dst plain eq_refl eq_refl eq_refl _).
  exists [fn;WInt 13],None,(mkFrame plain (fr_env initial) [] None (Enter (site_label site) None)),(-1),
    (mkConfig (mkFrame plain (fr_env initial) [] None (Exec (site_label site) [] (JRet (Tmp (TAtom "x"))))) [] heap (-2)),
    (Ret (WInt 13)).
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - apply rt_step,open_core,step_next. reflexivity.
  - repeat split.
Qed.

Example nested w : ServiceBoundary.runs [root] save route source here (resume_external here site (bound 42) written) /\
  ExitHistory.trace w (ServiceBoundary.effect [root] save route) heap written /\
  final source (resume_external here site (bound 42) written) (Ret (WInt 42)) /\ load_bytes written 64 4 = 13.
Proof.
  destruct (nested_boundary w source) as (Accepted & Paid & Store).
  assert (Site : open_site source here site) by (left; repeat split).
  destruct (ServiceDelivery.resume [root] save route w heap source here site [fn;WInt 13] (Ret (WInt 42)) written
    (bound 42) Site eq_refl eq_refl Accepted Paid (ExitHistory.begin _ _ _)) as [Run Trace].
  exact (conj Run (conj Trace (conj eq_refl Store))).
Qed.
