(** The object passed in RSI must name both the public adapter and the
    fast body. The two addresses come from the same linked listing. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Plan Layout Amd64Word Amd64Machine Amd64ProcedureLoop Amd64File
  Amd64AuditCompiler SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage.
From Backend Require FixedActivation.
From Backend Require Import MainFiles MainReplay MainSpace.
Local Open Scope Z_scope.

(** The adapter reads its destination from a word that every represented heap preserves. *)
Theorem target : FixedActivation.target W0 (files root) first.
Proof.
  split; [reflexivity|]. exists 66%nat. split; [reflexivity|]. split.
  - split.
    + intros v m Hist. exact (MainSpace.word v m 17768 Hist ltac:(unfold fixed; intros; lia)).
    + intro Fixed. do 4 eexists. exists 5%nat. repeat split; reflexivity.
  - change (program (files root)) with (source O). change (call_function first) with main.
    let plan := eval vm_compute in (Abi.lower_function (Abi.module_symbols (source O)) main) in
    lazymatch plan with Some ?p => exists p; split; [vm_compute; reflexivity|];
      let ctx := eval vm_compute in (Amd64StaticUsesLines.allocated_context (Abi.module_symbols (source O)) main p) in
      lazymatch ctx with Some ?rc => exists rc; split; vm_compute; easy end end.
Qed.
