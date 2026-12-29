(** A pointer argument carries a [[lower]] word as well as an address.
    For a data pointer, the lower names a region in the heap. For a
    function pointer, the linker assigns the lower to the function
    object. The caller must use that word even if the callee only
    compares the pointer with null. *)

From Stdlib Require Import ZArith.
From Nanofil Require Import Term Values Memory.
From Backend Require Import Amd64Checks Amd64NativeHeap.

Definition selection_root (T : name -> option Z) m ro lw cap :=
  native_root m ro lw cap \/ exists n, cap = Fn n /\ T n = Some lw.

(** A pointer to data still needs a heap entry. The linker cannot
    supply one by assigning the same address to a function. *)
Lemma data_root T m ro lw cap :
  selection_root T m ro lw cap -> (forall n, cap <> Fn n) -> native_root m ro lw cap.
Proof. intros [Root|(n & Eq & _)] Data; [exact Root|now destruct (Data n Eq)]. Qed.

(** A heap entry at the same address cannot justify a different lower
    for a function pointer. *)
Lemma function_root T m ro lw n :
  selection_root T m ro lw (Fn n) <-> T n = Some lw.
Proof.
  split; [|intro Found; right; now exists n].
  intros [Root|(f & Eq & Found)]; [|congruence].
  inversion Root. unfold object_cap in *.
  match goal with H : (if ?flag then _ else _) = Fn _ |- _ => destruct flag in H; discriminate end.
Qed.
