(** The linker can fold two copies of a [[thunk]] into one. Both
    callers then see the same indirect call and result test. Even the
    copy the loader chooses has a second owner for its continuation. *)
From Stdlib Require Import String List ZArith.
From Backend Require Import Asm Layout FunctionImage SelectIndirectLink FoldExample.
Import ListNotations.
Local Open Scope string_scope.

Example folded_send : placed files locate units symbols /\
  (forall i, nth_error (listing (side i)) 164 = Some generic_line /\
    nth_error (listing (side i)) 165 = Some (ins "test" "b" [imm 1;reg "al"])) /\
  folded files locate units symbols a 165 b 165 /\
  locate (pc b 165) = Some (b,165%nat) /\
  ~ unique_line files locate b 165 /\ ~ unique_line files locate a 165.
Proof.
  split; [exact layout|]. split; [intros i; destruct (side i); split; reflexivity|].
  split; [apply shared_line; reflexivity|]. split; [reflexivity|]. split.
  - intros [_ Other]. specialize (Other a ltac:(discriminate)). vm_compute in Other. discriminate.
  - intros [Here _]. vm_compute in Here. discriminate.
Qed.
