(** A call through the linkage table can reach a compiled [[getter]]
    instead of leaving the image. We check the destination and binding
    of each such call in all four files. *)
From Backend Require Import FunctionImage JointFiles JointWorld.
From Backend Require EntryServices.

Lemma services (available : bool) : direct_services (files available) locate V.
Proof. apply EntryServices.exact_check. destruct available; vm_compute; reflexivity. Qed.
