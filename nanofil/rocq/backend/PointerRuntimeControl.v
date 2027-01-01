(** The four-file runtime preserves every frame on its stack. An unrelated
    pair of stack pointers can still register byte 40, where the runtime
    clears the initialization lock. No execution reaches that frame. *)
From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Step Amd64Flow Amd64File Gimso SelectRep SelectRuntime SelectTerms ImageViews SelectCrossEdge FunctionImage SelectImport SelectContext.
From Backend Require Import JointFiles JointWorld.
From Backend Require Indirect LinkedStack PointerRuntime JointCore Amd64ProcedureLoop.
Import ListNotations.
Local Open Scope Z_scope.
Definition low (sp:Z) := mkMachine (fun r => match r with RDI => 128 | RSP => sp | _ => 0 end)
  (fun _ => false) (fun x => if x =? 40 then 1 else 0) (fun _ => true).
Definition inner := mkFunctionCall (call_label first) (call_function first) [] PublishedData.memory (low 32).
Definition D := Footprint (fun x => x = 40) (fun _ _ => False).
Definition F := Context (low 33) (fun _ => False) 0 [] empty_frame (SelectFootprint.plain (fun _ => False)) (fun _ => false) (fun _ => 0) [].
Lemma reg : registered_generic (active_world V root empty_frame) (low 33) inner F D.
Proof.
  assert (Out : ~ reserved (low 32) 40).
  { unfold reserved, cc, cc_at. change (~ (0-32768 <= 40 < 40 \/ 128 <= 40 < 128+24 \/ 128+128 <= 40 < 128+640)). lia. }
  split.
  - split; [intros x ->; split; [vm_compute; easy|exact Out]|].
    split; [intros p cap Bad; contradiction|].
    split.
    + intros x -> n g flag Hit. destruct (published_entry n g flag Hit) as [_ [-> _]]. right. vm_compute. easy.
    + split; [intros p cap Bad; contradiction|]. split.
      * intros x _; split; [intros (k & i & Bad & _)|intros b obj Bad]; contradiction.
      * split; intros b Bad; contradiction.
  - split.
    + intro x. change (x = 40 <-> False \/ (40 <= x < 41 /\ ~ reserved (low 32) x)).
      split; [intros ->; right; split; [lia|exact Out]|intros [Bad|[Range _]]; [contradiction|lia]].
    + split; [intros; split; [contradiction|intros [Bad|Bad]; contradiction]|].
      split; [intros; split; [contradiction|intros [Bad|Bad]; contradiction]|].
      split; [intro i; split; [contradiction|intros [_ [Bad _]]; contradiction]|intros k i; split; [contradiction|intros [_ Bad]; contradiction]].
Qed.
Lemma conflict : ~ honest (active_world V root D) (SelectCrossEdge.rt (files true root)).
Proof.
  intro H. pose proof (registered_ok _ _ H first Amd64GetterCold.end_name (low 100) (ViewCold.finish (low 100))) as Keep.
  assert (Permit : checked_input (active_world V root D) Amd64GetterCold.end_name (low 100)).
  { left. right. repeat split; vm_compute; easy. }
  specialize (Keep Permit ltac:(repeat split; vm_compute; easy) eq_refl).
  assert (Spare : forall x, private D x -> ~ lent first x).
  { intros x ->. unfold lent, cc, cc_at. vm_compute. intuition discriminate. }
  discriminate (proj1 (Keep Spare 40 eq_refl)).
Qed.
(** The old contract requires the helper to preserve the lock byte. *)
Theorem obstruction : ~ Indirect.child_runtime (raw true) V providers.
Proof.
  intro H. apply conflict.
  assert (Pc : exists q, Amd64ProcedureLoop.label_pc (code (files true root)) (call_label inner) = Some q).
  { eexists. vm_compute. reflexivity. }
  destruct Pc as [q Eq]. exact (H root root q empty_frame D inner F (low 33) (JointCore.start true) Eq (or_intror reg)).
Qed.
Lemma unreachable : ~ LinkedStack.within V root first D.
Proof. intro H. exact (conflict (JointCore.on_stack true root D H)). Qed.

(** The same runtime meets the contract for every reached binding. *)
Theorem accepted extra : PointerRuntime.reached (extra:=extra) (raw true) locate units relocate V providers root first.
Proof. apply PointerRuntime.on_stack. exact (JointCore.on_stack true). Qed.
