(** A variadic function can run ordinary instructions and call a
    [[getter]] from its private frame. Together these cases close
    the two remaining rows of the joint image proof. *)
From Backend Require Joint JointOpen JointFamilies AdapterDispatchRows AdapterGetter AdapterLocalGetter.

Section PrivateRoots.
Context {extra : list Values.ptr}.
Theorem rows : JointOpen.rows (extra:=extra).
Proof.
  intros count arms raw locate units relocate V providers provide start first files Linked Services evidence
    Good Getter Offer i D c Test os A md Entry Built a m Eq Policy.
  split.
  - exact (AdapterDispatchRows.dispatch (extra:=extra) raw locate units relocate V providers start first i D c os a m (Good i) Test Entry Built).
  - pose proof Entry as (_ & _ & _ & Honest & _).
    exact (AdapterGetter.row (extra:=extra) (pointer:=JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services i D c os a m evidence (Getter i D c) (provide i)
      AdapterLocalGetter.local Offer (Good i) Honest Test Built Policy).
Qed.

Theorem supplied_image_roots : Joint.supplied_image_roots (extra:=extra).
Proof. exact (JointOpen.closes (extra:=extra) rows). Qed.
End PrivateRoots.

(** With no private roots the initial registration holds in every memory. *)
Theorem supplied_image : Joint.supplied_image.
Proof.
  intros T base source listing points count Accepted choose H unit_at patches pairs V providers library provide marks start first
    raw owner files L locate units relocate W Resolve Place Providers Inventory Checked Library Services Honest Fixed Outside
    Rows Space Maps Loans.
  refine (supplied_image_roots (extra:=nil) T base source listing points count Accepted choose H unit_at patches pairs
    V providers library provide marks start first Resolve Place Providers Inventory Checked Library Services Honest Fixed
    Outside Rows Space Maps Loans _).
  intros p [].
Qed.
