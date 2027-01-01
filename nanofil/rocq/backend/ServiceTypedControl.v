(** The service writes 13 and returns 42. The next instruction reads
    that result from the allocated home and subtracts five. *)
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Runtime Semantics ExternalMachine IRNotation.
From Backend Require Import Regs OpaqueService Located LocatedAllocation LocatedTyped OpenLocated SelectTerms ReplayWitness ServiceControl.
From Backend Require SelectInv SelectTyped ServiceLink ServiceTyped.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition worker := ir_fn{ "export" "send"(P %"p", W %"x") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q"(W %"x"); %"z" : W = Sub %"r", #5 => ret %"z"
} }.
Definition program := [IFunc worker].
Definition g := mkEnvironment program [] free_res None [4096].
Definition layout := OpenLocated.layout_of program.
Definition pm := lo_place layout worker.
Definition event1 := ReturnAt 4096 (operand reply) (label reply) (dest reply) (args reply)
  [ir{ %"z" : W = Sub %"r", #5 }] ir{ ret %"z" } (actual reply) (answer reply) written.
Definition entry := mkFrame worker (fr_env initial) [] None (Enter (label reply) None).
Definition at_call := mkLConfig (mkLFrame worker homes [] None (source event1)) [] heap (-2).
Definition child u := mkFunctionCall "send" worker [fn;WInt 13] heap u.
Definition start := mkLConfig (placed entry homes) [] heap (-1).
Definition check := mkLConfig (mkLFrame worker homes [] None (Exec (label reply)
  (b_insts (hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks worker))) (branch event1))) [] heap (-2).

Lemma good : SelectInv.program_ok program g.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros f [Eq|[]]. injection Eq as <-. vm_compute. reflexivity.
  - split.
    + intros f pl rc bs b i [Eq|[]]. injection Eq as <-. intros _ _ _ [<-|[]] [<-|[<-|[<-|[]]]]; exact I.
    + split; [reflexivity|]. split; [intros s p []|].
      intros x m r t Bytes Free a. rewrite (proj1 (free_res_retention _ _ _ _ Free)). apply Bytes.
Qed.

Lemma prefix : starts layout worker [fn;WInt 13] heap (-1) (mkConfig entry [] heap (-1)) start /\
  lstep g layout start check /\ lstep g layout check at_call.
Proof.
  split.
  - exists entry,homes. split; [reflexivity|]. split; [|now split].
    intros n k x Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];
      injection Eq as <- <-; try discriminate; injection 1 as <-; reflexivity.
  - split.
    + eapply lstep_local with (s0:=homes) (s1:=homes) (s2:=homes) (c':=config_of layout check);
        try apply loses_same; try reflexivity.
      * apply step_next. reflexivity.
      * split; [|intros; reflexivity]. intros n k Listed [Def|Changed]; [contradiction|exfalso; apply Changed; reflexivity].
    + eapply lstep_local with (s0:=homes) (s1:=homes) (s2:=homes) (c':=mkConfig (mkFrame worker (put (TAtom "q") fn (view (lo_place layout worker) homes)) [] None (source event1)) [] heap (-2));
        try apply loses_same; try reflexivity.
      * apply step_next. reflexivity.
      * split; [|intros; reflexivity]. intros n k Listed _. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]; injection Eq as <- <-; reflexivity.
Qed.

Definition resumed := mkLConfig (mkLFrame worker updated [] None (target event1)) [] written (-2).
Lemma located E : lstep_with [root] E save g layout (Some event1) at_call resumed.
Proof.
  exists homes,homes,updated,(put (TAtom "r") (WInt 42) (view (lo_place layout worker) homes)).
  split; [intros h H; reflexivity|]. split.
  - split; [vm_compute; repeat split|]. split; [vm_compute; reflexivity|]. split.
    + split; [reflexivity|]. split; [eexists; reflexivity|]. split; [eexists; reflexivity|].
      exists 13. repeat split.
    + split; [exact bounded|vm_compute; reflexivity].
  - split; [intros h H; reflexivity|]. split; [|reflexivity]. split.
    + intros n k Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];
        injection Eq as <- <-; intros [Def|Changed]; try reflexivity.
      * destruct Def as [Bad|[]]. discriminate.
      * exfalso. apply Changed. reflexivity.
    + intros [r| | ] Keep; try reflexivity. destruct r; try reflexivity.
      exfalso. apply (Keep (TAtom "r") W); vm_compute; tauto.
Qed.

Definition result_store := fun h => match h with HReg HR10 => CNarrow 37 | _ => updated h end.
Definition done := mkLConfig (mkLFrame worker result_store [] None (Exec (label event1) [] (branch event1))) [] written (-2).

Lemma subtract : lstep g layout resumed done.
Proof.
  eapply lstep_local with (s0:=updated) (s1:=updated) (s2:=result_store)
    (c':=mkConfig (mkFrame worker (put (TAtom "z") (WInt 37) (view pm updated)) [] None
      (Exec (label event1) [] (branch event1))) [] written (-2)); try apply loses_same; try reflexivity.
  - apply step_next. reflexivity.
  - split.
    + intros n k Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];
        injection Eq as <- <-; intros [Def|Changed]; try reflexivity.
      * destruct Def as [Bad|[]]. discriminate.
      * exfalso. apply Changed. reflexivity.
    + intros [r| | ] Keep; try reflexivity. destruct r; try reflexivity.
      exfalso. apply (Keep (TAtom "z") W); vm_compute; tauto.
Qed.

Example after_service L u :
  ServiceTyped.reached [root] save (ServiceLink.linked [root] save L) program g (child u) resumed /\
  located_operands layout resumed /\ read_temp pm updated (TAtom "r") W = Some (WInt 42) /\
  lstep g layout resumed done /\ located_operands layout done /\
  lfinal g layout done (Ret (WInt 37)) /\ load_bytes (lc_mem done) 64 4 = 13.
Proof.
  pose (R := ServiceTyped.checked [root] save L).
  assert (Input : SelectTyped.inputs_ok program (child u)).
  { split; [now left|]. split; [intro; cbn; lia|]. split.
    - repeat constructor; cbn; lia.
    - repeat constructor; cbn; lia. }
  assert (Path : ServiceTyped.reached [root] save R program g (child u) resumed).
  { destruct prefix as (Start & One & Two).
    exists (-1),(mkConfig entry [] heap (-1)),start. split; [reflexivity|]. split; [exact Start|].
    eapply rt_trans; [apply rt_step; exists None; apply located_core; exact One|].
    eapply rt_trans; [apply rt_step; exists None; apply located_core; exact Two|].
    apply rt_step. exists (Some event1). apply located. }
  pose proof (ServiceTyped.operands [root] save R (ServiceTyped.checked_boundary _ _ _) program g (child u)) as Typed.
  split; [exact (ServiceTyped.linked_reach _ _ _ _ _ _ _ Path)|].
  split; [exact (proj1 (Typed resumed good Input Path))|]. split; [reflexivity|]. split; [exact subtract|].
  split.
  - apply (fun P => proj1 (Typed done good Input P)). destruct Path as (fuel & init & first & Neg & Start & Run).
    exists fuel,init,first. split; [exact Neg|]. split; [exact Start|].
    eapply rt_trans; [exact Run|]. apply rt_step. exists None. apply located_core. exact subtract.
  - split; [exists result_store; split; [apply loses_same|reflexivity]|reflexivity].
Qed.
