(** Which outside calls did the function make before it returned?
    At each cut we keep a run of the IR from the start of the call.
    The run records which results the linker allowed at each import. *)

From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Memory Semantics.
From Backend Require Import Asm Amd64AuditCompiler Amd64Machine Amd64Flow Amd64Procedure Amd64File
  Located LocatedAllocation Gimso OpenLocated SelectRep SelectFile SelectDriver SelectRouting.
From Backend Require SelectRun.
Import ListNotations.

Lemma extend_run E md ge c l next : open_reached E md ge c l ->
  open_lreachable E ge (layout_of md) l next -> open_reached E md ge c next.
Proof.
  intros (fuel & init & first & Neg & Start & Run) Tail.
  exists fuel,init,first. split; [exact Neg|]. split; [exact Start|].
  eapply rt_trans; eassumption.
Qed.

Definition tracking E md ge (allowed : function_call -> Prop) (inv : function_call -> lconfig -> nat -> machine -> Prop) c l pc u :=
  inv c l pc u /\ allowed c /\ open_reached E md ge c l.

(** Every instruction either extends the run, stops with a result,
    or reaches the next cut. At a stop we can also forget the extra
    facts about the returned frame when the client only needs safety. *)
Lemma track_by {E md os rt} (a : addresses rt (output_lines os)) (mode : routing a) ge (allowed : function_call -> Prop) inv c stop l pc u
    (source target : FileCall.exit_contract) :
  (forall c why v o m, source c why v o m -> target c why v o m) ->
  run_by mode (OutsideStep:=E) FileCall.owned source ge (layout_of md) (cuts os md) (rep os md inv) c stop l pc u ->
  allowed c -> open_reached E md ge c l ->
  run_by mode (OutsideStep:=E) FileCall.owned target ge (layout_of md) (cuts os md)
    (rep os md (tracking E md ge allowed inv)) c stop l pc u.
Proof.
  intros Project Tree Allowed Reach. apply as_tree in Tree. apply as_tree.
  revert stop l pc u Tree Reach. fix IH 5. intros stop l pc u Tree.
  destruct Tree as [l pc u [Site State]|l next pc u name At Path Tail|
    l pc u op suf args x At Permit Stay Next Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume]; intro Reach.
  - apply SelectRun.leaf. split; [exact Site|split; [exact State|now split]].
  - eapply SelectRun.label_step; [exact At|exact Path|]. apply (IH _ _ _ _ Tail).
    eapply extend_run; [exact Reach|now apply lift_run].
  - eapply SelectRun.local_step; [exact At|exact Permit|exact Stay| | |exact Progress].
    + intros h j v Choice Step. destruct (Next h j v Choice Step) as (next & Path & More).
      exists next. split; [exact Path|]. apply (IH _ _ _ _ More). eapply extend_run; eassumption.
    + intros h why v Choice Step. specialize (Halt h why v Choice Step).
      destruct why as [[j| |]| | | | |]; try exact Halt.
      all: destruct Halt as (last & o & Steps & Final & Exit & Result); exists last,o.
      all: split; [exact Steps|].
      all: split; [exact Final|].
      all: split; [exact Exit|now apply Project].
  - eapply SelectRun.transfer; [exact At|exact Permit|exact Away|exact Ask|].
    intros v Accept Prefix. destruct (Resume v Accept Prefix) as (next & Path & More).
    exists next. split; [exact Path|]. apply (IH _ _ _ _ More). eapply extend_run; eassumption.
Qed.

(** A single file uses the same tracking rule with its own schedule. *)
Definition track_segment {E md os rt} (a : addresses rt (output_lines os)) hs :=
  @track_by E md os rt a (FileRun a hs).
