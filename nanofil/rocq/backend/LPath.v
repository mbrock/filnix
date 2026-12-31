(** The compiled override and the library helper both return before
    the worker reads its saved pointer. We execute the linked IR to
    check the result and the memory after cleanup. *)
From Stdlib Require Import List String ZArith Lia Bool Relations.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics Validate ExternalMachine ExternalCalls Identity.
From Backend Require Import LData LMachine LIR OpenIR SelectLocalSpace InitialCaps.
From Backend Require LinkedIR SelectRecursive SelectLocalFrame SelectBank History LocalEffect LocatedMemory SelectRuntime.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Ltac advance m := match goal with |- clos_refl_trans _ (open_step ?eff ?ge) ?c ?d =>
  let f := eval vm_compute in (c_frame c) in let cs := eval vm_compute in (c_callers c) in
  let n := eval vm_compute in (c_fuel c) in change (open_reachable eff ge (mkConfig f cs m n) d) end.
Ltac core m := eapply rt_trans; [apply rt_step,open_core; eapply step_next; reflexivity|advance m].
Ltac call_at s proof := eapply rt_trans; [apply rt_step; eapply open_return with (site:=s);
  [left; repeat split; reflexivity|reflexivity|exact proof|reflexivity]|].
(** The helper call needs no further compiled crossing. *)
Lemma leaf : LinkedIR.E_link links gc ds [WPtr q] m29 RetVoid m73.
Proof. exists O. split; [reflexivity|exact library]. Qed.
(** The override first writes 29 and then lets the helper write 73. *)
Lemma crossing : LinkedIR.E_link links gb ps [WPtr q] mw RetVoid m73.
Proof.
  eapply LinkedIR.compiled_return with (dst:=gc) (f:=paint); [reflexivity|reflexivity|reflexivity|].
  exists [WPtr q],None. eexists. exists (-1). eexists. exists RetVoid.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - core mw. core mw. core m29. call_at ds leaf. apply rt_refl.
  - repeat split; reflexivity.
Qed.
(** The worker recovers 61 through its saved pointer before releasing the slot. *)
Lemma wrapper : LinkedIR.E_link links ga ws [WPtr p;WPtr q] m0 (Ret (WInt 61)) out.
Proof.
  eapply LinkedIR.compiled_return with (dst:=gb) (f:=wrapfn); [reflexivity|reflexivity|reflexivity|].
  exists [WPtr p;WPtr q],None. eexists. exists (-1). eexists. exists (Ret (WInt 61)).
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split.
  - core m0. core m0. core m0. eapply rt_trans; [apply rt_step,open_core; eapply step_fresh with (base:=lo); [reflexivity|exact fresh0]|].
    advance (allocated m0 (local_req 8) lo). core (allocated m0 (local_req 8) lo). core mw. call_at ps crossing.
    advance m73. core m73. core m73. core m73. core m73. core out. apply rt_refl.
  - repeat split; reflexivity.
Qed.
(** The root forwards the value without another memory change. *)
Example result : LinkedIR.runs (LinkedIR.E_link links) ga root [WPtr p;WPtr q] m0 (site_result ws) (Ret (WInt 61)) out.
Proof.
  eexists. exists (-1). eexists. exists (Ret (WInt 61)). split; [reflexivity|]. split; [lia|]. split.
  - core m0. call_at ws wrapper. apply rt_refl.
  - repeat split; reflexivity.
Qed.
