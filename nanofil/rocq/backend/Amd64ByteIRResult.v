(** We follow the jump into the second block of the
    byte function. The block computes a pointer but uses
    the earlier [[proof]] and a displacement for the load.
    Both paths to the address agree, including the reduction
    to a machine word. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Ops Semantics.
From Backend Require Import Amd64Word Amd64ByteFamily Amd64ByteIR Amd64ByteIRSteps.
From Nanofil Require Import IRNotation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and the read

    A [[flight]] takes the low bits of the two operands
    before adding them. The displacement on a raw load adds
    first and takes the low bits of the sum. The two
    computations give the same address for any operands. *)

Definition byte_shifted d p :=
  put (TAtom "a") (WPtr (mkPtr (raw_address (ptr_addr p) d) (ptr_cap p))) (granted_byte p).

Definition enter_read n d m p :=
  mkConfig (byte_frame n d (granted_byte p) (Enter (TAtom "next") (Some (TAtom "entry"))))
    [] (byte_written n m p) 1.

Definition compute_read n d m p :=
  mkConfig (byte_frame n d (granted_byte p) (Exec (TAtom "next")
    [ir{ %"a" = %"p" +p #d };
     ir{ %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0" }] ir{ ret %"y" }))
    [] (byte_written n m p) 0.

Definition pending_read n d m p :=
  mkConfig (byte_frame n d (byte_shifted d p) (Exec (TAtom "next")
    [ir{ %"y" : W = (RawLoad (LdNarrow Ub) d) %"chk0" }] ir{ ret %"y" }))
    [] (byte_written n m p) 0.

Definition byte_return n d m p :=
  let e := put (TAtom "y") (WInt (byte_value n d)) (byte_shifted d p) in
  mkConfig (byte_frame n d e (Exec (TAtom "next") [] ir{ ret %"y" }))
    [] (byte_written n m p) 0.

Lemma byte_adds n d m p :
  step (byte_env n d) (compute_read n d m p) = Next (pending_read n d m p).
Proof.
  unfold pending_read, byte_shifted.
  change (raw_address (ptr_addr p) d) with (wrap S64 (ptr_addr p + d)).
  rewrite <- wrap_add_l, <- wrap_add_r. reflexivity.
Qed.

Lemma byte_reads n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  step (byte_env n d) (pending_read n d m p) = Next (byte_return n d m p).
Proof.
  intros Range Fit Grant.
  cbn -[int_load_res byte_function byte_env byte_written raw_address byte_value].
  now rewrite (byte_integer_load n d m p Range Fit Grant).
Qed.

Lemma byte_returns n d m p :
  step (byte_env n d) (byte_return n d m p) = Done (Ret (WInt (byte_value n d))).
Proof.
  change (Done (Ret (WInt (byte_value n d mod 2 ^ 32))) = Done (Ret (WInt (byte_value n d)))).
  rewrite Z.mod_small; [reflexivity|]. pose proof (byte_value_range n d). lia.
Qed.

(** ## The only final memory and outcome

    If the word check succeeds, the store changes exactly
    its eight bytes. The subsequent load reads one of these
    bytes and returns it without a sign extension. A failed
    check traps with the original memory. *)

Theorem byte_success_iff n d m p m' o :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  (byte_run n d m p m' o <->
    m' = byte_written n m p /\ o = Ret (WInt (byte_value n d))).
Proof.
  intros Range Fit Grant. pose proof (byte_grant_bounds _ _ Fit Grant) as Limits.
  assert (Zero : raw_address (ptr_addr p) 0 = ptr_addr p).
  { unfold raw_address. rewrite Z.add_0_r. apply Z.mod_small. lia. }
  assert (Check : step (byte_env n d) (pending_check n d m p) = Next (pending_store n d m p)).
  { now rewrite check_decision, Zero, Grant. }
  assert (Jump : step (byte_env n d) (after_store n d m p) = Next (enter_read n d m p))
    by reflexivity.
  assert (Enter : step (byte_env n d) (enter_read n d m p) = Next (compute_read n d m p))
    by reflexivity.
  rewrite byte_enter, (returns_after _ _ _ _ _ Check),
    (returns_after _ _ _ _ _ (store_granted n d m p Zero Grant)),
    (returns_after _ _ _ _ _ Jump), (returns_after _ _ _ _ _ Enter),
    (returns_after _ _ _ _ _ (byte_adds n d m p)),
    (returns_after _ _ _ _ _ (byte_reads n d m p Range Fit Grant)),
    (returns_now _ _ _ _ _ (byte_returns n d m p)).
  reflexivity.
Qed.

Corollary byte_success n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  byte_run n d m p (byte_written n m p) (Ret (WInt (byte_value n d))).
Proof.
  intros Range Fit Grant. apply (byte_success_iff n d m p _ _ Range Fit Grant).
  now split.
Qed.

Theorem byte_trap_iff n d m p why m' o :
  0 <= ptr_addr p < 2 ^ 64 ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some (RTrap why) ->
  (byte_run n d m p m' o <-> m' = m /\ o = Trap why).
Proof.
  intros Address Denied. apply byte_trap_raw.
  unfold raw_address. now rewrite Z.add_0_r, Z.mod_small by exact Address.
Qed.

Corollary byte_trap n d m p why :
  0 <= ptr_addr p < 2 ^ 64 ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some (RTrap why) ->
  byte_run n d m p m (Trap why).
Proof.
  intros Address Denied. apply (byte_trap_iff n d m p why _ _ Address Denied).
  now split.
Qed.
