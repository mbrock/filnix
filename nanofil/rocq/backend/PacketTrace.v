(** A call crosses a file boundary, but most instructions stay in one
    listing. We join those local runs at the getter and the adapter. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics ExternalMachine.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Flow Amd64Step Amd64File Amd64Machine
  Amd64Word Amd64Memory Amd64Procedure Amd64AuditInterface Amd64ProcedureLoop SelectFootprint
  Gimso SelectTerms SelectRuntime SelectRep SelectContext SelectImport SelectCrossEdge SelectCrossLinks
  SelectStack SelectMap SelectFramedSafety FunctionImage PacketFixture PacketImage PacketHeap PacketRuntime
  PacketPlacement PacketSpace PacketLinks PacketFirst PacketStates PacketFacts PacketScan.
From Backend Require PacketRoot SelectLibrary SelectIndirectLink.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
From Stdlib Require Import Relations.
Definition local_step i (a b : nat * machine) := let '(pc,v) := a in let '(pc',v') := b in
  match nth_error (code (pair i)) pc with
  | Some (Label (LSym _)) => pc' = S pc /\ v' = v
  | Some (Ins op suf operands) => exists h, step pair locate relocate i pc h (Ins op suf operands) v = Some (next i pc' None,v')
  | _ => False end.
Definition local_steps i := clos_refl_trans _ (local_step i).
Fixpoint follow n i pc v := match n with
  | O => Some pc
  | S n' => match nth_error (code (pair i)) pc with
    | Some (Label (LSym _)) => follow n' i (S pc) v
    | Some (Ins op suf operands) => match step pair locate relocate i pc quiet (Ins op suf operands) v with
      | Some (next j q None,t) => if Fin.eq_dec i j then follow n' j q t else None | _ => None end
    | _ => None end end.
Lemma follow_steps n i pc v last : follow n i pc v = Some last -> local_steps i (pc,v) (last,run n i pc v).
Proof.
  revert pc v. induction n; intros pc v; cbn [follow run]; [intros [= <-]; constructor 2|].
  destruct (nth_error (code (pair i)) pc) as [[sym|fixop|op suf operands|]|] eqn:Here; try discriminate.
  - destruct sym; try discriminate. intro H. eapply rt_trans; [|exact (IHn _ _ H)]. apply rt_step. unfold local_step. rewrite Here. now split.
  - destruct (step pair locate relocate i pc quiet (Ins op suf operands) v) as [[[j q [e|]|why] t]|] eqn:Step; try discriminate.
    destruct (Fin.eq_dec i j) as [<-|Ne]; [|discriminate]. intro H. eapply rt_trans; [|exact (IHn _ _ H)].
    apply rt_step. unfold local_step. rewrite Here. now exists quiet.
Qed.
Definition reach := reaches pair locate relocate src first.
Lemma onward log i a b : local_steps i a b -> reach log i (fst a) (snd a) -> reach log i (fst b) (snd b).
Proof.
  intro Path. induction Path; [|auto|auto]. destruct x as [pc v], y as [last t]. cbn [fst snd]. unfold local_step in H.
  destruct (nth_error (code (pair i)) pc) as [[sym|fixop|op suf operands|]|] eqn:Here; try contradiction.
  - destruct sym; try contradiction. destruct H as [-> ->]. intro R. eapply skip; eassumption.
  - destruct H as [h Step]. intro R. eapply execute with (change:=None); eassumption.
Qed.
Lemma advance log i pc s n last : reach log i pc s -> follow n i pc s = Some last -> reach log i last (run n i pc s).
Proof. intros R H. exact (onward log i (pc,s) (last,run n i pc s) (follow_steps n i pc s last H) R). Qed.
Definition getter_log := [back dst src 202 getter_answer; into src 201 getter_input dst r].
Definition body_state := run 46 dst q start.
Definition y := run 42 dst 5 body_state.
Definition v := run 1 dst 118 y.
Definition z := run 17 src 297 v.
Definition hop i pc s := match nth_error (code (pair i)) pc with
 | Some (Ins op suf args) => match step pair locate relocate i pc quiet (Ins op suf args) s with
   | Some (next j q (Some (into _ _ _ _ _)),_) => Some (j,q,true)
   | Some (next j q (Some (back _ _ _ _)),_) => Some (j,q,false)
   | _ => None end
 | _ => None end.
Lemma cross i pc s j q d : hop i pc s = Some (j,q,d) -> let t := run 1 i pc s in
  exists op suf args, nth_error (code (pair i)) pc = Some (Ins op suf args) /\
    step pair locate relocate i pc quiet (Ins op suf args) s = Some (next j q
      (Some (if d then into i pc s j q else back i j q t)),t).
Proof.
  unfold hop. cbn [run]. destruct (nth_error _ _) as [[sym|f|op suf args|]|]; try discriminate.
  destruct (step _ _ _ _ _ _ _ _) as [[[k a [[l b u h z0|l b c u]|]|why] t]|] eqn:Step; try discriminate;
    intros [= <- <- <-]; exists op,suf,args; split; try reflexivity;
    destruct (event_of _ _ _ _ _ _ _ _ _ _ _ _ Step) as [[_ Bad]|[Bad|Bad]]; congruence.
Qed.
Lemma combine n i pc s last rest : follow n i pc s = Some last -> run (n+rest) i pc s = run rest i last (run n i pc s).
Proof.
  revert pc s. induction n; intros pc s; cbn [follow run Nat.add]; [now intros [= <-]|].
  destruct (nth_error _ _) as [[sym|f|op suf args|]|]; try discriminate.
  - destruct sym; try discriminate. apply IHn.
  - destruct (step _ _ _ _ _ _ _ _) as [[[j q [e|]|why] t]|]; try discriminate.
    destruct (Fin.eq_dec i j) as [<-|Ne]; [apply IHn|discriminate].
Qed.
Lemma to_call : reach getter_log src p u.
Proof.
  assert (G : reach [] src 201 getter_input).
  { refine (advance [] src 5 input 94 201 _ _). constructor 1. reflexivity. vm_compute; reflexivity. }
  set (g := run 1 src 201 getter_input). set (a := run 2 dst r g).
  assert (One : hop src 201 getter_input = Some (dst,r,true)) by (vm_compute; reflexivity).
  destruct (cross _ _ _ _ _ _ One) as (op & suf & args & Here & Step).
  assert (H : reach [into src 201 getter_input dst r] dst r g).
  { exact (execute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G Here Step). }
  assert (Two : follow 2 dst r g = Some 50%nat) by (vm_compute; reflexivity).
  pose proof (advance _ dst r g 2 50 H Two) as J.
  assert (Three : hop dst 50 a = Some (src,202%nat,false)) by (vm_compute; reflexivity).
  destruct (cross _ _ _ _ _ _ Three) as (op' & suf' & args' & Here' & Step').
  assert (Lt : reach [back dst src 202 (run 1 dst 50 a);into src 201 getter_input dst r] src 202 (run 1 dst 50 a)).
  { exact (execute _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ J Here' Step'). }
  assert (Eq : getter_answer = run 1 dst 50 a).
  { unfold getter_answer,a. rewrite <- (combine _ _ _ _ _ 1 Two). unfold g. unfold run at 1; fold run. rewrite Here,Step. reflexivity. }
  rewrite <- Eq in Lt. refine (advance _ src 202 getter_answer 56 p Lt _). vm_compute; reflexivity.
Qed.
