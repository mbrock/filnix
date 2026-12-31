(** The same four files can run with or without space to promote the
    argument packet. Both starting states meet the linked theorem's
    premises, even though only the successful run reaches the worker
    and calls the leaf with a local object still live. *)
From Stdlib Require Import List Bool ZArith Eqdep_dec.
From Backend Require Import JointFiles JointWorld.
From Backend Require ResolutionControl JointEntry JointBase JointSpace JointPacket
  JointServices JointLoans JointCore JointInstance.
From Backend Require JointHonest.
From Backend Require LinkedSafety LinkedStack.
Import ListNotations.
Local Open Scope Z_scope.

Section FourFiles.
Variable available : bool.
Let helpers := JointFiles.runtime available.

Definition image := LinkedSafety.Build_linked_image T 0 source lines points 4 ResolutionControl.same patch [].
Definition choices := LinkedSafety.Build_routing_choices image choose providers library provide below.
Example passes : LinkedSafety.check_image image choices helpers V first = true.
Proof. vm_compute. reflexivity. Qed.

(** The line map carries a proof that the compiler reproduced the listing.
    Both checks establish the same Boolean equality. *)
Lemma same_build : LinkedSafety.accepted image choices helpers V first passes = JointFiles.accepted.
Proof. apply (UIP_dec bool_dec). Qed.

Example loaded : LinkedSafety.entry_state image choices helpers V root first passes.
Proof.
  constructor; unfold LinkedSafety.files; try rewrite same_build.
  - exact JointEntry.entry.
  - exact JointInstance.outside.
  - exact (JointBase.globals available).
  - intro Has. exact (proj2 (JointCore.local_root available Has)).
Qed.

Example laws : LinkedSafety.representation_laws image choices helpers V root first passes.
Proof.
  constructor; try unfold LinkedSafety.files; try rewrite same_build.
  - exact JointSpace.stack_law.
  - intro Has. exact (proj1 (JointCore.local_root available Has)).
  - exact (JointPacket.packet available).
Qed.

Example linked : LinkedSafety.link_facts image choices helpers V root first passes.
Proof.
  constructor; try unfold LinkedSafety.files; try rewrite same_build.
  - exact (JointServices.services available).
  - intros i D c how _ _ _ n Bad. discriminate.
Qed.

Example supplied : LinkedSafety.runtime_contract image choices helpers V root first passes.
Proof.
  constructor; try unfold LinkedSafety.at_entry; try unfold LinkedSafety.files; try rewrite same_build.
  - exact (JointBase.sound available).
  - exact (JointCore.start available).
  - exact (JointBase.maps available).
  - exact (JointLoans.guarded available).
  - apply (LinkedStack.child (raw available) units V providers locate relocate root first).
    intros j D Within. apply (JointHonest.runtime available j D). intros x X.
    destruct (Within x X) as [Old|[Low _]]; [contradiction|exact Low].
  - intros i D c how _ _ _ n Bad. discriminate.
  - intros i D c how At Frame Sources.
    exact (proj1 (proj2 (JointInstance.supply available i D c how At Frame Sources))).
Qed.

Example external : LinkedSafety.library_contract image choices helpers V root first passes.
Proof.
  constructor; unfold LinkedSafety.covers, LinkedSafety.at_entry, LinkedSafety.files; rewrite same_build.
  - intros i D c how _ Frame _ x Member _. exact (JointCore.grants available i D c how Frame x Member).
  - intros i D c how _ Frame _ x Member _. exact (JointCore.grants available i D c how Frame x Member).
  - intros i D c how _ Frame _ x Member _. exact (JointCore.grants available i D c how Frame x Member).
Qed.
Definition safe := LinkedSafety.linked_memory_safe image choices helpers V root first passes loaded laws linked supplied external.
End FourFiles.
