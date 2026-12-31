(** A private [[frame]] can use only part of the stack that the public caller lends.
    We use this inclusion to run a private instruction sequence under the public access rules. *)
From Backend Require BufferedBase.
From Stdlib Require Import List ZArith Relations Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Word Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditCompiler Amd64File Amd64LoopGuard Located Gimso SelectRep SelectCall SelectFragment
  SelectFile SelectReturn SelectRouting.
From Backend Require ProviderRoot BufferEntry OpenLocated SelectRun.
Import ListNotations.
Local Open Scope nat_scope.
From Backend Require Import SelectStack SelectTerms.
Local Open Scope Z_scope.
Lemma provider {rt code} {a : Amd64File.addresses rt code} (mode : routing a) E w ge lo cut rep c stop l pc u :
  run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.checked E w ge) ge lo cut rep c stop l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned (BufferedBase.result E w ge) ge lo cut rep c stop l pc u.
Proof.
  intro Run. apply as_tree in Run. apply as_tree.
  refine (SelectRun.carry_path a E E _ _ (BufferedBase.checked E w ge) _ ge lo c cut rep rep l stop l pc u
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) _ Run (rt_refl _ _ _)).
  intros last why v o _ Done. destruct why; try exact Done.
  unfold BufferedBase.result. destruct (BufferedOrigin.fixed_buffer c); [now left|].
  split; [|discriminate]. unfold PacketRoot.result. destruct (PacketRoot.adapter c); [exact Done|].
  split; [now left|discriminate].
Qed.
Section Root.
Variable c inner : function_call.
Let s := call_machine c.
Let b := call_machine inner.
Lemma nested md cs current v links m u p n need : BufferedBase.root c inner ->
  chain md b cs (call_machine current) v links -> borrowed inner current ->
  FileCall.owned current m u p n need -> BufferEntry.owned c m u p n need.
Proof.
  intros R Chain View Access. destruct R as (Low & _ & TLS & Limit & _ & Args). fold b s in Low,TLS,Limit.
  destruct (local_owned md inner current cs v links m u p n need Chain View Access)
    as [Stack|[Thread|[[Read (i & Arg & Lo & Hi)]|Heap]]]; unfold BufferEntry.owned; fold s.
  - left. fold b in Stack. intuition lia.
  - right. left. now rewrite <- TLS.
  - destruct Args as [Same|Args]; [unfold b,s in Low; rewrite Same in Low; lia|].
    specialize (Args i Arg). fold s b in Args. fold b in Lo,Hi. left. intuition (lia || congruence).
  - right. right. right. now rewrite <- TLS.
Qed.
End Root.
Theorem adapter_fragment {result : FileCall.exit_contract} (LocalExit : local_exit result) outer inner {rt code} (a : addresses rt code) ge lo post lines pc l u resume :
  BufferedBase.root outer inner ->
  line_at a (caller_pc (call_machine inner)) = Some resume ->
  fragment result a inner ge lo post lines pc l u -> fragment_with BufferEntry.owned result a outer ge lo post lines pc l u.
Proof.
  intros Root Local. revert pc l u. induction lines as [|line tail IH]; intros pc l u Run; [exact Run|].
  specialize (IH (S pc)).
  destruct line as [[|name]| |op suf args|]; try contradiction; [now apply IH|].
  destruct Run as [(o & Decode & Access) Step]. split.
  - exists o. split; [exact Decode|]. intros p n need Touch. destruct (Access p n need Touch) as [Own|Cap]; [left|now right].
    exact (nested outer inner [] [] inner (call_machine inner) [] _ _ _ _ _ Root (chain_nil _ _ _) (or_introl eq_refl) Own).
  - intro h. specialize (Step h). destruct (file_step a h pc (Ins op suf args) u) as [[[j|why] v]|] eqn:Run; [| |contradiction].
    + destruct Step as (next & Path & [[-> More]|Exit]); exists next; split; try assumption.
      * left. split; [reflexivity|now apply IH].
      * now right.
    + destruct why as [[addr| |]| | | | |]; try exact Step.
      2: { destruct Step as (last & out & Path & Final & Exit & Fail).
           exists last,out. split; [exact Path|]. split; [exact Final|]. split; [exact Exit|].
           exact (proj2 LocalExit inner outer _ _ _ Fail). }
      destruct Step as (last & outcome & _ & _ & _ & ReturnedHere).
      pose proof (proj1 LocalExit _ _ _ _ _ ReturnedHere) as Eq.
      pose proof (returned_outside _ _ _ _ _ _ _ _ Decode Run) as Outside.
      unfold caller_pc in Local. congruence.
Qed.
