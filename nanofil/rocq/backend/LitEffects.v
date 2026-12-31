(** The library keeps the caller’s stack separate from the message. *)
From Stdlib Require Import List String ZArith Lia Bool.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
 Amd64Checks Amd64Aux Gimso SelectTerms SelectRep SelectRuntime SelectFootprint SelectHeap
 ImageViews Amd64AuditTransfer Amd64AuditRegisters Amd64NativeHeap.
From Backend Require DirectGrants SelectFree SelectPublication LockHelpers.
From Backend Require Import LitFiles LitLinks LitSlot.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition w := LitLinks.W empty_frame.
Definition clear s := 128 + stack_slack <= limit s /\ 128 <= tls s /\ 128 <= stack s.
Lemma clear_frame u : DirectGrants.frame first u -> clear u.
Proof. intros [->|(L & T & S & _)]; [vm_compute;easy|]. unfold clear. rewrite L,T. change (98312 <= stack u < 131400) in S. split; [vm_compute;easy|split; [vm_compute;easy|lia]]. Qed.
Lemma keep v t m u K ro arr J flag aux (loan:function_call -> Prop) :
 (forall c, loan c -> clear (call_machine c)) -> history t u -> authorized w K -> authorized w J -> heap_on J u flag aux t ->
 keeps_heap w K loan v t m ro arr J u flag aux.
Proof.
 intros High H Old Auth Heap. split; [exact Heap|]. split; [exact Auth|].
 split; [intros k i Held; contradiction (Old k i Held)|].
 split; [intros; eapply no_shadow; [exact H|exact Heap|exact Auth]|].
 split; [|split; [intros c _ _ x Bad; contradiction|]].
 - intros c L _ x X b r B R. destruct (High c L) as (Low & Thread & Stack).
   pose proof (plain _ _ _ _ _ H Heap) as Zero. pose proof (LitLinks.range _ _ _ _ H R).
   split; [|split; [intros [NZ _]|intros a q (o & _ & _ & NZ & _)]; contradiction (NZ (Zero b r B R))].
   destruct X as [Res|Meta|Frame|n g f Row Range|g Bad|y d o a lw Ch D F P NZ].
   + unfold reserved,cc,cc_at in Res; lia.
   + pose proof (meta empty_frame _ Meta); lia.
   + destruct Frame as (p & o & _ & Hi & [[A|(i & [I _] & A)]|(q & Aux & A)]);
      try pose proof (storage_floor (call_machine c) (stack (call_machine c)+8) p o q 128 ltac:(lia) ltac:(lia) Aux); lia.
   + destruct (published_entry _ _ _ Row) as (_ & -> & _). change (16 <= x < 32) in Range. lia.
   + contradiction.
   + contradiction (NZ (Zero d o D F)).
 - intros c L _ y M C. destruct (High c L) as (Low & Thread & Stack).
   eapply LitLinks.move; [exact H|exact Heap|exact Auth|exact M|]. intros x X. apply C. unfold cc,cc_at; lia.
Qed.
