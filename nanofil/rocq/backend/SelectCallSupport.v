(** Once the caller can read each argument, the private entry can
    carry every word of the packet. A pointer contributes two long
    words. A floating argument keeps its width even when it travels
    through an integer register. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Layout SelectDirectPacket SelectFamilies.

Theorem checked_support x private args : forallb (mixed_argument x) args = true ->
  supports private (Abi.fast_args args) = true.
Proof.
  unfold supports. destruct (extra_moves _ _); [|reflexivity].
  induction args as [|[k v] args IH]; [reflexivity|].
  cbn [forallb]. rewrite andb_true_iff. intros [Head Tail]. specialize (IH Tail).
  unfold Abi.fast_args in *. destruct k; try discriminate; exact IH.
Qed.
