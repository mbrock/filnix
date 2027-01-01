(** The service at 4096 returns 42 and stores 13. The allocated body
    reaches its return instruction, but the old machine invariant asks
    for a second execution that cannot reach this point. *)
From Stdlib Require Import List String ZArith Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics Runtime ExternalMachine.
From Backend Require Import OpaqueService Located LocatedAllocation OpenLocated SelectTerms ReplayWitness ServiceControl.
From Backend Require SelectInv SelectLiveness ServiceBoundary ServiceProducer ServiceReach SelectFileExit.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition child u := mkFunctionCall "send" send [fn;WInt 13] heap u.
Definition start := mkLConfig (placed initial homes) [] heap (-1).
Definition check := mkLConfig (mkLFrame send homes [] None (Exec (label reply)
  (b_insts (hd (mkBlock (TAtom "entry") [] [] JRetVoid) (fn_blocks send))) (branch reply))) [] heap (-2).

Lemma program : SelectInv.program_ok md ge.
Proof.
  destruct ReplayWitness.accepted as (V & Plain & Reads).
  split; [exact V|]. split; [exact Plain|]. split; [exact Reads|].
  split; [reflexivity|]. split; [intros s p []|].
  intros x m r t Bytes Free a. rewrite (proj1 (free_res_retention _ _ _ _ Free)). apply Bytes.
Qed.

Lemma prefix : starts lo send [fn;WInt 13] heap (-1) (mkConfig initial [] heap (-1)) start /\
  lstep ge lo start check /\ lstep ge lo check here.
Proof.
  split.
  - exists initial,homes. split; [reflexivity|]. split; [|now split].
    intros n k x Listed. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[]]]]];
      injection Eq as <- <-; try discriminate; injection 1 as <-; reflexivity.
  - split.
    + eapply lstep_local with (s0:=homes) (s1:=homes) (s2:=homes) (c':=config_of lo check);
        try apply loses_same; try reflexivity.
      * apply step_next. reflexivity.
      * split; [|intros; reflexivity]. intros n k Listed [Def|Changed]; [contradiction|exfalso; apply Changed; reflexivity].
    + eapply lstep_local with (s0:=homes) (s1:=homes) (s2:=homes) (c':=mkConfig (mkFrame send (put (TAtom "q") fn (view (lo_place lo send) homes)) [] None (source reply)) [] heap (-2));
        try apply loses_same; try reflexivity.
      * apply step_next. reflexivity.
      * split; [|intros; reflexivity]. intros n k Listed _. vm_compute in Listed. destruct Listed as [Eq|[Eq|[Eq|[Eq|[]]]]]; injection Eq as <- <-; reflexivity.
Qed.

Lemma finish : lfinal ge lo next (Ret (WInt 42)).
Proof. exists updated. split; [apply loses_same|reflexivity]. Qed.

Example new_reach L u : ServiceReach.reached [root] save L md ge (child u) next.
Proof.
  destruct prefix as (Start & One & Two).
  exists (-1),(mkConfig initial [] heap (-1)),start. split; [reflexivity|]. split; [exact Start|].
  eapply rt_trans; [apply rt_step; exists None; apply located_core; exact One|].
  eapply rt_trans; [apply rt_step; exists None; apply located_core; exact Two|].
  apply rt_step. exists (Some reply). apply located.
Qed.

Example service_return L (u : Amd64Machine.machine) : exists fr fuel ir,
  call_frame (call_function (child u)) (call_arguments (child u)) = Some fr /\ fuel < 0 /\
  ServiceBoundary.runs [root] save L ge (mkConfig fr [] heap fuel) ir /\
  final ge ir (Ret (WInt 42)) /\ load_bytes (c_mem ir) 64 4 = 13.
Proof.
  pose proof (new_reach L u) as Run.
  destruct (ServiceProducer.replay _ _ _ _ _ _ _ Run next (rt_refl _ _ _) (or_introl eq_refl) program)
    as (fr & fuel & ir & Frame & Neg & Path & [_ [_ [Memory _]]] & Done).
  exists fr,fuel,ir. split; [exact Frame|]. split; [exact Neg|]. split; [exact Path|].
  split; [exact (Done _ finish)|]. rewrite Memory. reflexivity.
Qed.

Example old_invariant_impossible u : ~ SelectLiveness.reached md ge (child u) next.
Proof.
  intro Run. destruct (SelectFileExit.named LinkedIR.E_boundary md ge (child u) next Run next
    (rt_refl _ _ _) (or_introl eq_refl) program) as (fr & fuel & ir & Frame & Neg & Path & _ & Done).
  vm_compute in Frame. injection Frame as <-. exact (old_body _ _ _ _ Neg Path (Done _ finish)).
Qed.
