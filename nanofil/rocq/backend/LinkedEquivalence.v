(** Grouping the obligations by who proves them must preserve the
    original guarantee. We state the type of [linked_memory_safe]
    explicitly and recover [Joint.supplied_image] from it. *)
From Stdlib Require Import Bool Eqdep_dec.
From Backend Require Import LinkedSafety.

Definition grouped : Prop := forall (image : linked_image) (choices : routing_choices image)
    (runtime : ImageEnvironment.helpers) (V : @ImageViews.views (size image))
    (start : Fin.t (size image)) (first : SelectTerms.function_call)
    (passed : check_image image choices runtime V first = true),
  entry_state image choices runtime V start first passed ->
  representation_laws image choices runtime V start first passed ->
  link_facts image choices runtime V start first passed ->
  runtime_contract image choices runtime V start first passed ->
  library_contract image choices runtime V start first passed ->
  let fs := files image choices runtime V first passed in
  ImageExtended.safe_extended fs (Ownership.locate (size image) (addresses image) (image_base image))
    (fun i => link_unit image (Ownership.number (size image) i))
    (fun i => Resolution.resolve (symbols image) (relocations image) (Ownership.number (size image) i))
    V (NextChoice.links fs (DirectManifest.owner (providers image choices))) start first.

Theorem same_claim : Joint.supplied_image <-> grouped.
Proof.
  split; [intros _; exact linked_memory_safe|].
  intros Claim T base source listing points count ok choose H unit_at patches pairs V providers library provide marks start first
    raw owner fs L locate units relocate W Resolve Place Providers Inventory Checked Library Services Honest Ready Outside
    Globals Space Stack Loans Reserve Load Child Supply.
  pose (im := Build_linked_image T base source listing points count unit_at patches pairs).
  pose (ch := Build_routing_choices im choose providers library provide marks).
  assert (Pass : check_image im ch H V first = true).
  { unfold check_image. cbn [im ch symbols image_base modules listings addresses size LinkedSafety.choose].
    destruct (bool_dec _ true) as [other|bad]; [|contradiction].
    replace other with ok by apply (UIP_dec bool_dec).
    repeat rewrite andb_true_iff. exact (conj (conj (conj (conj Resolve Place) Providers) Inventory) Checked). }
  assert (Eq : ok = accepted im ch H V first Pass)
    by apply (UIP_dec bool_dec).
  subst ok.
  apply (Claim im ch H V start first Pass).
  - constructor; try assumption. intro Has. exact (proj2 (Reserve Has)).
  - constructor; try assumption. intro Has. exact (proj1 (Reserve Has)).
  - constructor; [exact Services|]. intros i D c how At Frame Sources n N.
    unfold DirectGetter.provided. apply orb_true_iff.
    destruct (proj1 (Supply i D c how At Frame Sources) n N) as [Lib|[Agree [Check _]]].
    + left. exact Lib.
    + right. apply andb_true_iff. exact (conj Agree Check).
  - constructor; try assumption.
    + intros i D c how At Frame Sources n N Failed.
      destruct (proj1 (Supply i D c how At Frame Sources) n N) as [Lib|[_ [_ Contract]]].
      * exfalso. exact (diff_true_false (eq_trans (eq_sym Lib) Failed)).
      * exact Contract.
    + intros i D c how At Frame Sources. exact (proj1 (proj2 (Supply i D c how At Frame Sources))).
  - constructor.
    + intros i D c how At Frame Sources x X _. exact (proj2 (proj2 (Supply i D c how At Frame Sources)) x X).
    + intros i D c how At Frame Sources x X _. exact (proj2 (proj2 (Supply i D c how At Frame Sources)) x X).
    + intros i D c how At Frame Sources x X _. exact (proj2 (proj2 (Supply i D c how At Frame Sources)) x X).
Qed.
