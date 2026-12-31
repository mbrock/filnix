(** The [[fast-generic-convention|adapter]] cannot choose the body's
    initial store until the helper returns the address of the saved
    arguments. We check each machine step and its permissions before
    handing the returned machine to the body proof. The entry proof
    stops at this cursor. [PacketDriver.enter] follows the cursor
    until it can match the returned machine to an IR state. *)
From Backend Require BufferEntry.
From Stdlib Require Import List String ZArith Lia Relations.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Plan Layout Regs EmitObject Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64ProcedureLoop Amd64File Amd64Labels Amd64LoopGuard Amd64AuditCompiler Amd64Compiled
  Located Gimso SelectRep SelectFile SelectFragment SelectRuntime SelectRouting SelectGenericPosition
  SelectVariadicSave SelectVariadicStep SelectVariadicRoute SelectRetained SelectDriver SelectLayout SelectRoutes.
From Backend Require SelectRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
From Backend Require Import SelectSpill SelectTerms.
From Backend Require PacketTransfer SelectLocalStart SelectExternal.
Section Cursor.
Context {rt code} (a : addresses rt code) (mode : routing a) (c : function_call)
  (continue : nat -> machine -> Prop).
Let m := call_memory c.
Let xs := call_arguments c.

(** A prefix has no return to the sender. The helper can stop, or
    execution continues with the actual machine that it returned. *)
Inductive cursor : nat -> machine -> Prop :=
| handoff p u : continue p u -> cursor p u
| local p u op suf args : let x := Ins op suf args in
    nth_error code p = Some x -> stays mode x u ->
    (exists o, file_decode code x = Some o /\ forall q n r, file_attempted a o u q n r ->
      BufferEntry.owned c m u q n r \/ file_read rt code q n r \/
      singleton_read rt (mkMemoryAccess q n r) \/ marking_read rt (mkMemoryAccess q n r) \/
      function_object_read rt (mkMemoryAccess q n r)) ->
    (forall h, (exists j v, file_step a h p x u = Some (Go j,v) /\ cursor j v) \/
      exists name v, file_step a h p x u = Some (Halt (RuntimeStop name Exhausted),v)) -> cursor p u.

Lemma walk lo l label : lc_mem l = m -> lf_at (lc_frame l) = Snapshot xs label ->
  forall lines pc u post, placed_at code pc lines -> stays_on mode lines -> reaches mode c pc u ->
  trace a (PacketTransfer.physical c) lo l lines u post ->
  (forall v, post v -> reaches mode c (pc + List.length lines)%nat v -> cursor (pc + List.length lines)%nat v) ->
  cursor pc u.
Proof.
  intros Mem At lines. induction lines as [|[| |op suf args|] rest IH]; intros pc u post Here Stay Reach Path Done;
    try contradiction.
  - rewrite Nat.add_0_r in Done. exact (Done u Path Reach).
  - destruct (placed_cons _ _ _ _ Here) as [Head Tail].
    destruct Path as [(o & Decode & Permit) Step]. pose proof (Stay _ (or_introl eq_refl) u) as Local.
    eapply local; [exact Head|exact Local| |].
    + exists o. split; [exact Decode|]. intros q n r Touch. rewrite <- Mem.
      destruct (Permit q n r Touch) as [[S|[T|[(_ & i & Bad & _)|Rest]]]|[Other|(_ & _ & Cap)]];
        [left; now left|left; right; now left|contradiction|left; right; right; now right|now right|].
      rewrite At in Cap. destruct Cap as [(x & y & z & [] & _)|[(_ & _ & _ & j & b & i & Bad & _)|[(_ & j & d & k & y & tail & jump & list & z & next & Bad & _)|(_ & ptr & val & cap & base & Bad & _)]]]; discriminate.
    + intro h. destruct (Step h pc) as (v & Go & More). left. exists (S pc),v. split; [exact Go|].
      eapply IH; [exact Tail|intros x X; apply Stay; now right|eapply reach_step; eassumption|exact More|].
      cbn [List.length] in Done. now rewrite Nat.add_succ_r in Done.
Qed.
End Cursor.
Print Assumptions walk.
