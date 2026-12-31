(** The three returns restore the state saved by the corresponding
    calls, including the link to the worker's [[frame]]. We check the
    machine state here. The cursor supplies the IR execution. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Regs Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop Amd64File Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews JointFiles JointWorld JointReplay.
From Backend Require StackWindow SelectFramed SelectReturn.
Import ListNotations.
Local Open Scope nat_scope.
Definition at_run n := match run true n with Some (_,_,_,v) => v | None => s end.
Definition returns entry last i j pc :=
  let u := at_run entry in let v := at_run last in
  let k := address_of (addr (files true j)) pc in
  (exists log, reaches (files true) locate relocate root first (back i j pc v :: log) j pc v) /\
  locate (SelectReturn.caller_pc u) = Some (j,pc) /\
  StackWindow.full first v /\
  forall label f xs m, SelectFramed.restored (mkFunctionCall label f xs m u) k v.
Local Abbreviation replay := (MachineReplay.replay (files true) locate relocate).

(** The log grows on the last step. This rules out a stale return
    event left by an earlier instruction. *)
Lemma last_step n l a p u i j pc log t v :
  replay (S n) l a p u = Some (back i j pc t :: log,j,pc,v) ->
  match replay n l a p u with Some (prev,_,_,_) => List.length prev = List.length log | None => False end -> t=v.
Proof.
  revert l a p u. induction n as [|n IH]; intros l a p u.
  all: cbn [MachineReplay.replay].
  all: destruct (nth_error _ _) as [[symb|fixed|op suf args|dir]|] eqn:At; try discriminate.
  all: try (destruct symb; try discriminate).
  all: try (destruct (FunctionImage.step _ _ _ _ _ _ _ _) as [[[dst q change|why] z]|] eqn:Step; try discriminate).
  - intros [= -> _ _ _]. cbn. lia.
  - destruct change as [e|]; [|intros [= -> _ _ _]; cbn; lia].
    intros [= E _ _ _ V] _. destruct (event_of _ _ _ _ _ _ _ _ _ _ _ _ Step) as [[_ Bad]|[Bad|Back]]; congruence.
  - intro Run. exact (IH l a (S p) u Run).
  - intro Run. exact (IH (match change with Some e => e::l | _ => l end) dst q z Run).
Qed.
Lemma logged n i j pc :
  match run true (S n),run true n with
  | Some (back a b r _ :: log,dst,q,_),Some (prev,_,_,_) => a=i /\ b=j /\ r=pc /\ dst=j /\ q=pc /\ List.length prev = List.length log
  | _,_ => False end ->
  exists log, reaches (files true) locate relocate root first (back i j pc (at_run (S n)) :: log) j pc (at_run (S n)).
Proof.
  unfold at_run. destruct (run true (S n)) as [[[[[|[|a b r t] log] dst] q] v]|] eqn:Run; try contradiction.
  pose proof (last_step n [] root 5 s a b r log t v) as Last.
  destruct (run true n) as [[[[prev k] z] y]|] eqn:Prev; [|contradiction].
  intros (-> & -> & -> & -> & -> & Len). specialize (Last Run). unfold run in Prev. rewrite Prev in Last. specialize (Last Len). subst t.
  exists log. exact (MachineReplay.sound (files true) locate relocate root first (S n) [] root 5 s ltac:(apply begin_at; reflexivity) _ _ _ _ Run).
Qed.
Local Opaque at_run.
Definition covered (u:machine) := forallb (fun n => mapped u (98304 + Z.of_nat n)%Z) (seq 0 (Z.to_nat (131408-98304))).
Lemma full u : covered u = true -> StackWindow.full first u.
Proof.
  intros Check x X. change (98304 <= x < 131408)%Z in X.
  apply forallb_forall with (x:=Z.to_nat (x-98304)) in Check; [|apply in_seq; rewrite Nat.add_0_l; lia].
  now replace (98304+Z.of_nat (Z.to_nat (x-98304)))%Z with x in Check by lia.
Qed.
Ltac check_return :=
  split; [apply logged; vm_compute; easy|];
  split; [vm_compute; reflexivity|]; split;
  [apply full; vm_compute; reflexivity|];
  intros label f xs m; unfold SelectFramed.restored; cbn [call_machine];
  split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|];
  split; [intros r [<-|[<-|[<-|[<-|[<-|[]]]]]]|]; vm_compute; reflexivity.
Example adapter : returns 108 159 vi root 328.
Proof. check_return. Qed.
Example leaf : returns 198 208 li wi 30.
Proof. check_return. Qed.
Example worker : returns 173 216 wi root 58.
Proof. check_return. Qed.
