(** A variadic function can run ordinary instructions and call a
    [[getter]] from its private frame. Together these cases close
    the two remaining rows of the joint image proof. *)
From Backend Require Joint JointOpen AdapterDispatchRows AdapterGetter AdapterLocalGetter.

Theorem rows : JointOpen.rows.
Proof.
  intros count arms raw locate units relocate V providers library provide marks start first files Linked Services
    G Offer i D c Test os A md Entry Built a m Eq Policy.
  split.
  - exact (AdapterDispatchRows.dispatch raw locate units relocate V providers library provide marks start first i D c os a m G Test Entry Built).
  - pose proof G as (Good & _). pose proof Entry as (_ & _ & _ & Honest & _).
    exact (AdapterGetter.row raw locate units relocate V providers start first Linked Services i D c os a m (provide i)
      AdapterLocalGetter.local Offer (Good i) Honest Test Built Policy).
Qed.

Theorem supplied_image : Joint.supplied_image.
Proof. exact (JointOpen.closes rows). Qed.
