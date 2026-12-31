(** A nested adapter copies the result before its caller can make
    another call. We run the copy with the private stack bounds and
    show that the public call owns every byte it touches. *)
From Backend Require BufferedBase BufferedSegment.
From Stdlib Require Import List ZArith Relations.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64AuditCompiler Amd64File Located Gimso SelectRep SelectFile SelectRouting SelectStack.
From Backend Require ProviderRoot BufferEntry SelectRun OpenIR.
Import ListNotations.
Section Transport.
Context {rt code} {a : addresses rt code} (mode : routing a).

(** Keep the image's choices and routes. A proof under this policy
    cannot ask another file to run any part of the copy. *)
Definition local : routing a.
Proof.
  refine (ImageRun a (SelectRun.Policy (fun _ _ _ => True) (SelectRun.leaves (policy_of mode))
    (fun _ _ _ _ _ => False) (SelectRun.choice (policy_of mode))) (fun _ => False) _ _ _).
  - repeat split; intros; exact I.
  - exact (ordinary_here mode).
  - exact (runtime_here mode).
Defined.

(** A local copy cannot request a transfer. Its stack and buffer
    accesses all lie within the public call’s loan. *)
Lemma lift E result ge lo cut rep c root stop l pc u : BufferedBase.root c root ->
  run_by local (OutsideStep:=E) FileCall.owned (fun _ => result c) ge lo cut (fun _ => rep c) root stop l pc u ->
  run_by mode (OutsideStep:=E) BufferEntry.owned result ge lo cut rep c stop l pc u.
Proof.
  intros Root Run. apply as_tree in Run. apply as_tree.
  revert stop l pc u Run. fix IH 5. intros stop l pc u T.
  destruct T as [l pc u State|l next pc u n At Steps Tail|l pc u op suf args x At Permit Stay Next Halt Progress|
    l pc u op suf args accept x At Permit Away Ask Resume].
  - now apply SelectRun.leaf.
  - eapply SelectRun.label_step; [exact At|exact Steps|now apply IH].
  - eapply SelectRun.local_step; [exact At| |exact Stay| |exact Halt|exact Progress].
    + destruct Permit as [(o & Decode & Access)|(last & Step & o & Decode & Access)].
      * left. exists o. split; [exact Decode|]. intros p n r Touch.
        destruct (Access p n r Touch) as [Own|Other]; [left|now right].
        exact (BufferedSegment.nested c root [] [] root (call_machine root) [] _ _ _ _ _ Root (chain_nil _ _ _) (or_introl eq_refl) Own).
      * right. exists last. split; [exact Step|]. exists o. split; [exact Decode|]. intros p n r Touch.
        destruct (Access p n r Touch) as [Own|Other]; [left|now right].
        exact (BufferedSegment.nested c root [] [] root (call_machine root) [] _ _ _ _ _ Root (chain_nil _ _ _) (or_introl eq_refl) Own).
    + intros h j v Choice Step. destruct (Next h j v Choice Step) as (m & Path & More).
      exists m. split; [exact Path|now apply IH].
  - destruct Ask.
Qed.
End Transport.
