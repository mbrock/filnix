(** When a program calls another file, both functions use the same
    stack. A saved [[lower]] can point to the runtime's marker for
    freed objects even when the caller passes no arguments. *)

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

(** The caller saved 2064 at address 131472. Neither an object nor
    a function has that address. We check the frame separately from
    the arguments so the test depends only on the saved word. *)
Import SelectFramedCall.Redirect.
Example singleton_slot {rt} (a : addresses rt code) :
  let v := push_address before (address_of a 25) in
  traced_slot SelectFramedExample.model v (saved_origin v) 2064 /\
  object_region 2064 (m_regions m) = None /\
  (forall n, function_lower SelectFramedExample.model n <> Some 2064) /\
  caller_roots SelectFramedExample.model (fun _ => False) (fun _ => false) v m [].
Proof.
  intro v. split; [exact (proj2 (proj2 (SelectFramedCall.redirected a)))|].
  split; [reflexivity|]. split; [intros; discriminate|].
  assert (Only : forall p o, linked_frame v (saved_origin v) p o -> p = 131456 /\ o = 1536).
  { intros p o Link. induction Link as [Top|p o Link [-> _] NZ]; [split; reflexivity|].
    exfalso. apply NZ. reflexivity. }
  split; [exists [131456]; split; [reflexivity|split; [discriminate|reflexivity]]|]. split.
  - intros p o Link. destruct (Only _ _ Link) as [-> ->].
    split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|].
    split; [exists None; now left|]. split; [change (131440+8 <= 131456); lia|].
    split; [split; [right; change (128+24 <= 131456); lia|intros i I; change (0 <= i < 1) in I;
      right; change (128+24 <= 131456+16+8*i); lia]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [change (0+0 <= 1); lia|reflexivity].
  - split; [intros b obj Bad; contradiction|]. split; [intros p []|].
    intros b (p & o & Link & _ & _ & i & Range & _ & Word) Nonzero.
    destruct (Only _ _ Link) as [-> ->]. change (0 <= i < 1) in Range.
    assert (i = 0) by lia. subst i. change (2064 = b) in Word. subst b.
    right. right. repeat split; try reflexivity; discriminate.
Qed.

(** The runtime may restrict a helper to the original caller. A new
    return address alone then prevents the callee from borrowing the
    same storage under its own name. *)
Example original_loan c name v : c <> SelectFramedExample.c ->
  borrows SelectFramedExample.model SelectFramedExample.c name v /\
  ~ borrows SelectFramedExample.model c name v.
Proof. intro Different. split; [reflexivity|exact Different]. Qed.
