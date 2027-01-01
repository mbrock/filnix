(** We run the check of ResultCheck.v on small modules. A check that refused
    every result area would be safe and useless, so we first show modules that
    pass. We then show the three ways to fail. The caller ignores a large
    result, the two sides disagree about the size, or the compiler has no plan
    for a function. Each verdict also shows what the validator says. *)
From Stdlib Require Import String List ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Asm Plan Abi SetjmpExitLoop ResultRow ResultRun ResultCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The modules

    The function [asks] passes its two pointers to a function and reads the
    result r. The function [gives] returns at once. The function [both_held]
    calls [setjmp] and returns two pointers. *)
Definition asks r callee := mkFunc (TAtom "asks") (TAtom "export") RVoid [(P,TAtom "a");(P,TAtom "p")]
  [mkBlock (TAtom "start") [] [Call r (Global (TAtom callee)) handed] JRetVoid].
Definition gives ks ret := mkFunc (TAtom "gives") (TAtom "export") ks [(P,TAtom "a");(P,TAtom "p")] [mkBlock (TAtom "start") [] [] ret].
Definition verdicts md := (Validate.valid md,results_agree md).

(** ## Modules that pass

    The first module returns two pointers and the second a pointer and a long.
    Their callers read the results. *)
Example matching_passes : verdicts pair = (Some true,true) /\
  verdicts [IFunc (asks (CTuple [(TAtom "x",P);(TAtom "n",L)]) "gives");IFunc (gives (RTuple [P;L]) (JRets [Tmp (TAtom "a");Const 7]))] = (Some true,true).
Proof. split; vm_compute; reflexivity. Qed.
(** A call may ignore a result that fits in registers. *)
Example registers_pass : verdicts [IFunc (asks CVoid "gives");IFunc (gives (RClass P) (JRet (Tmp (TAtom "a"))))] = (Some true,true).
Proof. vm_compute. reflexivity. Qed.
(** The check does not look at a call to another file. Such a call goes through
    an entry that the linker chooses. *)
Example imports_pass : verdicts [IFunc (asks CVoid "elsewhere")] = (Some true,true).
Proof. vm_compute. reflexivity. Qed.

(** ## Modules that fail

    The validator accepts these two modules. The caller ignores the large
    result and reserves no area. *)
Example void_fails : verdicts [IFunc (asks CVoid "both_held");IFunc both_held] = (Some true,false) /\
  verdicts [IFunc (asks CVoid "gives");IFunc (gives (RTuple [P;L]) (JRets [Tmp (TAtom "a");Const 7]))] = (Some true,false).
Proof. split; vm_compute; reflexivity. Qed.
(** The caller reserves three words and the callee writes four. The validator
    refuses this module too, but the check does not rely on that. *)
Example size_fails : verdicts [IFunc (asks (CTuple [(TAtom "x",P);(TAtom "n",L)]) "both_held");IFunc both_held] = (Some false,false).
Proof. vm_compute. reflexivity. Qed.
(** The validator accepts a bare copy of a pointer, and the compiler has no
    plan for it. The check fails such a module. *)
Definition copies := mkFunc (TAtom "copies") (TAtom "export") RVoid [(P,TAtom "p")] [mkBlock (TAtom "start") [] [Let (TAtom "q") P Copy [Tmp (TAtom "p")]] JRetVoid].
Example unplanned_fails : verdicts [IFunc copies] = (Some true,false) /\ lower_function (module_symbols [IFunc copies]) copies = None.
Proof. split; vm_compute; reflexivity. Qed.
