(** A named variadic call enters a thunk before it reaches the
    adapter. The caller lends space for the outgoing words, both
    sets of saved registers and the thunk's copy of each word. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Layout SelectReservation SelectImportPacket.
Import ListNotations.
Local Open Scope Z_scope.

(** The thunk and the adapter each push a return address and save
    three registers. A pointer takes two words in the caller's packet
    and another two in the thunk's copy. *)
Definition promotion_depth args := import_pop args + import_alloc args + 64.

Lemma inline_depth args : (length args <= 32)%nat ->
  Forall (fun w => float_class (word_class w) = false) (Abi.fast_args args) ->
  0 <= import_pop args /\ 0 <= import_alloc args /\ promotion_depth args <= 1072.
Proof.
  intros Count Types.
  assert (Words : (length (Abi.fast_args args) <= 2 * length args)%nat).
  { clear Count Types. induction args as [|[k x] args IH]; [easy|].
    unfold Abi.fast_args in *. destruct k; cbn [flat_map app length]; lia. }
  destruct (reservation_size _ Types) as (Size & _ & Pos & _).
  split; [exact Pos|]. split; [apply import_alloc_nonnegative|].
  unfold promotion_depth,import_pop,import_alloc,round16,fifteen,sixteen.
  rewrite Size,Zlength_correct.
  assert ((Z.of_nat (length (Abi.fast_args args) - 4) + 1) / 2 < 31) by (apply Z.div_lt_upper_bound; lia).
  assert ((8 + 8 * Z.of_nat (length (Abi.fast_args args)) + 15) / 16 < 34) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.

(** The helper still needs space for its own return address. The
    body needs its incoming packet and two pushes before it checks
    the stack limit. *)
Lemma stack_room args lim before entry adapter helper body pop depth :
  promotion_depth args <= 1072 -> 0 <= import_pop args -> 0 <= import_alloc args ->
  0 <= pop -> lim <= before ->
  entry + 8 + import_pop args = before -> adapter + 8 + 24 + import_alloc args = entry ->
  helper + 24 = adapter -> body + 8 + pop = helper ->
  promotion_depth args + pop + 16 + Z.max 0 depth <= SelectRep.stack_slack ->
  lim - 1072 <= helper <= before /\ lim - SelectRep.stack_slack <= helper - 8 /\
  lim - SelectRep.stack_slack + depth <= body - 8 /\ lim - SelectRep.stack_slack <= body - 8.
Proof. unfold promotion_depth. lia. Qed.
