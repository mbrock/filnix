(** When a program calls another file, both functions use the same
    stack. The collector may have changed a pointer on that stack
    after the program started. The loader would now reject its saved
    [[lower]] even if the caller passed no arguments. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory.
From Backend Require Import Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  SelectStack SelectRuntime SelectContext.
From Backend Require SelectFramedCall SelectFramedExample.
Import ListNotations.
Local Open Scope Z_scope.

Lemma private_inside F w c v t : entered F w c -> private_change (call_machine c) v t ->
  private_change (outer F) v t.
Proof.
  intros (_ & _ & _ & _ & _ & Limit & TLS & Below & _) Change x Out.
  apply Change. rewrite Limit,TLS. lia.
Qed.

Theorem private_rebased F w c o image floor : outermost w o image floor -> outer F = call_machine o ->
  entered F w c -> forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
  represents_memory w t m /\
  lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c)).
Proof.
  intros Outer Base Entry v t m Hist Change. pose proof (private_inside _ _ _ _ _ Entry Change) as Inside.
  destruct Entry as (_ & _ & _ & _ & _ & _ & TLS & _). rewrite TLS,Base. rewrite Base in Inside.
  exact (private_writes _ _ _ _ Outer v t m Hist Inside).
Qed.

(** The caller saved 2064 at address 131472. The loader looks for
    an object or a function at 2064, but only the collector knows
    that address. It marks a pointer to an object that was freed. *)
Import SelectFramedCall.Redirect.
Example singleton_slot {rt} (a : addresses rt code) K ro args :
  let v := push_address before (address_of a 25) in
  ~ caller_roots SelectFramedExample.model K ro v m args.
Proof.
  intros v (_ & _ & _ & _ & Slots).
  destruct (Slots 2064 (proj2 (proj2 (SelectFramedCall.redirected a))) ltac:(discriminate))
    as [[_ [obj Bad]]|[n Bad]]; discriminate.
Qed.

(** The runtime may restrict a helper to the original caller. A new
    return address alone then prevents the callee from borrowing the
    same storage under its own name. *)
Example original_loan c name v : c <> SelectFramedExample.c ->
  borrows SelectFramedExample.model SelectFramedExample.c name v /\
  ~ borrows SelectFramedExample.model c name v.
Proof. intro Different. split; [reflexivity|exact Different]. Qed.
