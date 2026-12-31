(** A caller can declare more local objects after a call. The callee
    has released all its objects by then, so the caller can use any
    space it had before the call. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Semantics.
From Backend Require Import Amd64Machine Amd64Flow SelectTerms SelectRuntime.
From Backend Require History SelectBank.
Import ListNotations.
Local Open Scope Z_scope.

(** We apply the reservation rule to a call starting in the old
    memory with no saved objects. This isolates the interval that
    the next declaration needs. *)
Lemma pending (c:function_call) w m t : History.paid w m t ->
  2^47 <= fst (local_space w) -> SelectRuntime.stable w -> forall low n, fst (local_space w) <= low ->
  SelectLocalSpace.room (low,snd (local_space w)) m n -> SelectLocalSpace.room (low,snd (local_space w)) t n.
Proof.
  intros [_ Pay] High Stable low n Bound Room.
  destruct (Z_lt_ge_dec n 0) as [Neg|Pos].
  { destruct Room as (A & B & C & D & _). repeat split; try assumption. intros x X. lia. }
  destruct c as [s f args mem u].
  refine (SelectBank.restore _ _ _ t [] t (Pay (mkFunctionCall s f args m u) [] _ _ High Stable low n Bound ltac:(lia) Room) eq_refl).
  - intros b H. contradiction.
  - intros _ _ lo z _ _ H. now apply SelectBank.initially.
Qed.
