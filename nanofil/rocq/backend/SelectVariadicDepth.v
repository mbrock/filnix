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

(** If both register banks have room for the next n words, none of
    those words can spill. Each later word needs at most one stack slot. *)
Lemma spill_bound ks : forall rs x s n, (n <= length rs)%nat -> x + Z.of_nat n <= 8 ->
  s <= snd (fst (bank_locations ks rs x s)) <= s + Z.of_nat (length ks - n).
Proof.
  induction ks as [|k ks IH]; intros rs x s n G X; [cbn; lia|].
  cbn [bank_locations length]. destruct (float_class k).
  - destruct (Z.ltb_spec x eight); unfold eight in *.
    + specialize (IH rs (x+1) s (Nat.pred n) ltac:(lia) ltac:(lia)).
      destruct (bank_locations ks rs (x+1) s) as [[ls top] used]. cbn [fst snd] in *. lia.
    + specialize (IH rs x (s+1) n G X).
      destruct (bank_locations ks rs x (s+1)) as [[ls top] used]. cbn [fst snd] in *. lia.
  - destruct rs as [|r rs]; cbn [length] in G.
    + specialize (IH [] x (s+1) n G X).
      destruct (bank_locations ks [] x (s+1)) as [[ls top] used]. cbn [fst snd] in *. lia.
    + specialize (IH rs x s (Nat.pred n) ltac:(lia) ltac:(lia)).
      destruct (bank_locations ks rs x s) as [[ls top] used]. cbn [fst snd] in *. lia.
Qed.

(** The largest supported packet has 32 arguments. The caller and the
    thunk together reserve at most this many bytes for its promotion. *)
Abbreviation promotion_bound := (1072%Z).

Lemma mixed_depth args : (length args <= 32)%nat ->
  0 <= import_pop args /\ 0 <= import_alloc args /\ promotion_depth args <= promotion_bound.
Proof.
  intro Count.
  assert (Words : (length (Abi.fast_args args) <= 2 * length args)%nat).
  { clear Count. induction args as [|[k x] args IH]; [easy|].
    unfold Abi.fast_args in *. destruct k; cbn [flat_map app length]; lia. }
  pose proof (spill_bound (map word_class (Abi.fast_args args)) (form_short_regs Registers) 0 0 4
    ltac:(reflexivity) ltac:(lia)) as Bound. rewrite length_map in Bound.
  unfold promotion_depth,import_pop,import_alloc,reservation,typed_locations,stack_bytes,round16,fifteen,sixteen.
  rewrite Zlength_correct.
  set (top := snd (fst (bank_locations _ _ _ _))) in *.
  assert (0 <= (top+1)/2) by (apply Z.div_pos; lia).
  assert ((top+1)/2 < 31) by (apply Z.div_lt_upper_bound; lia).
  assert (0 <= (8 + 8 * Z.of_nat (length (Abi.fast_args args)) + 15) / 16) by (apply Z.div_pos; lia).
  assert ((8 + 8 * Z.of_nat (length (Abi.fast_args args)) + 15) / 16 < 34) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.

(** The helper still needs space for its own return address. The
    body needs its incoming packet and two pushes before it checks
    the stack limit. *)
Lemma stack_room args lim before entry adapter helper body pop depth :
  promotion_depth args <= promotion_bound -> 0 <= import_pop args -> 0 <= import_alloc args ->
  0 <= pop -> lim <= before ->
  entry + 8 + import_pop args = before -> adapter + 8 + 24 + import_alloc args = entry ->
  helper + 24 = adapter -> body + 8 + pop = helper ->
  promotion_depth args + pop + 16 + Z.max 0 depth <= SelectRep.stack_slack ->
  lim - promotion_bound <= helper <= before /\ lim - SelectRep.stack_slack <= helper - 8 /\
  lim - SelectRep.stack_slack + depth <= body - 8 /\ lim - SelectRep.stack_slack <= body - 8.
Proof. unfold promotion_depth. lia. Qed.
