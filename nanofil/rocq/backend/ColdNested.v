(** A tag mismatch starts a variadic adapter with the converted packet.
    The sender's scan identifies the adapter. The destination's listing
    then supplies its external and nested calls under the same snapshot. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics.
From Backend Require Import Asm Regs Amd64File Gimso SelectTerms SelectCrossEdge
  FunctionImage ImageViews Amd64Compiled Amd64AuditCompiler SelectDriver.
From Backend Require ColdHandlers ColdNestedRows ColdRemoteExternal ColdConverted ColdChosen
  ColdCrossing ColdRequest ColdLinked RemoteDispatchMiss RemoteDispatch RemoteHistory RemoteRows
  PortableCrossing PortableStart RemoteListing
  RemoteVariadic DirectManifest NextChoice JointFamilies Joint JointItems JointCallProof SendCut
  BufferedOrigin Ownership Frozen ImageEnvironment LibraryOffer FixedActivation DirectGrants.

Section Image.
Context {extra : list Values.ptr} {count : nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide plain : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let owner := DirectManifest.owner providers.
Let files := NextChoice.image raw owner V.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D (JointFamilies.ptr arms) actual.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable read : Z -> option Z.

Theorem nonfixed :
  SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first ->
  FixedActivation.admission (at_file V start) (files start) first ->
  DirectGrants.guarded_grants files V first locate relocate ->
  Joint.Supply_with (extra:=extra) (loader:=loader) raw units V providers locate relocate library plain marks start first ->
  RemoteListing.replies (extra:=extra) (loader:=loader) raw locate units relocate V providers library marks start first ->
  PortableCrossing.loader raw locate units relocate V providers library read (JointFamilies.ptr arms) = true ->
  PortableStart.listings raw locate units relocate V providers library marks read = true ->
  (forall i, RemoteVariadic.stable V read i) ->
  ColdHandlers.nonfixed (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs storage frames gs Linked Services.
Proof.
  intros Named Initial Grants Supply Replies Load Listings Stable log rest i p u j q v D c how d child bound receive
    Runtime Cross Parent _ Entry Event Account Off _.
  pose proof Named as (Good & _ & Envs & _ & Laws & _ & Check & [Pass _] & _).
  destruct (RemoteHistory.missed (extra:=extra) raw locate relocate V providers first i p u j q D c how d child bound receive rest Event Account)
    as [Ordinary|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & [[Fixed _]|[Adapter _]])].
  { destruct Event as (? & ? & ? & ? & ? & ? & ? & _ & _ & _ & Eq & _). congruence. }
  { congruence. }
  destruct (Good j) as (_ & _ & (os & Built & _) & _).
  pose proof (proj2 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Load i (Ownership.full _ i)))) as Scan.
  pose proof (RemoteDispatchMiss.checked raw locate units relocate V providers library read i j os Scan Built) as Checked.
  destruct (RemoteDispatchMiss.provider (extra:=extra) raw locate units relocate V providers library read i j os p u q D c how d child bound receive
    (Good j) (Stable i) Checked Event Adapter) as [[s Row] Body].
  apply andb_true_iff in Body as [Public Private].
  destruct (RemoteVariadic.inspected raw owner V locate read i j _ _ s d (Stable i) Row) as (Test & Plain & _ & Link & _).
  pose proof (proj1 (proj1 (andb_true_iff _ _) (proj1 (forallb_forall _ _) Check j (Ownership.full _ j)))) as Inventory.
  refine (proj1 (ColdConverted.missed_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first Linked Services
    (ColdCrossing.shared (extra:=extra) raw V providers) policy log rest i p u j q v D c how d child bound receive
    Good Laws Inventory Runtime Initial Envs Cross Parent Entry Event Account Test Plain Link _)).
  intros site ys pl rc K ro words Here Eq Child At Var TestAdapter Ready Plan Ctx. rewrite Eq in Child.
  pose proof Child as (Called & _ & _ & _ & _ & _ & Frame & _).
  pose proof (proj1 Ready) as Source. pose proof (proj1 Source) as Member.
  pose proof (proj1 (proj2 (Supply j d child _ Called Frame Source))) as Loans.
  pose proof (JointCallProof.helpers raw locate relocate V providers first j d child Grants Frame Member Loans) as Help.
  apply In_nth_error in Member as [k Index].
  assert (X : In (Item k (call_function child) pl rc SelectDriver.Entry) (items (program (files j)))).
  { apply item_origin. exists k,(call_function child),pl,rc. repeat split; try assumption. now left. }
  pose proof (RemoteRows.current _ _ _ _ Public X eq_refl) as Ok.
  pose proof (proj2 (JointItems.rows raw units V providers locate relocate library provide marks
    (JointFamilies.dyn arms) (JointFamilies.local arms) Pass j os Built)) as AllRows.
  pose proof (RemoteDispatchMiss.entries raw locate units relocate V providers library provide marks _ j os AllRows) as Entries.
  pose proof (ColdRemoteExternal.external (extra:=extra) (arms:=arms) raw locate units relocate V providers library start first
    T data hs storage frames gs Linked Services provide marks Named) as External.
  pose proof (PortableStart.listed raw locate units relocate V providers library marks read _ _ _ _ _ _ _ Good Stable Listings Here) as Listed.
  assert (Nested : ColdNestedRows.nested (extra:=extra) (arms:=arms) raw locate units relocate V providers start first
    T data hs storage frames gs Linked Services j).
  { refine (RemoteListing.framed (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first
      Initial Linked Services T data hs storage frames gs plain Named Supply Replies j _).
    rewrite (RemoteListing.check_discovered (extra:=extra) raw locate units relocate V providers library provide marks start first j) in Listed.
    eexists. exact Listed. }
  refine (RemoteDispatch.rows_by (extra:=extra) raw locate units relocate V providers library start first Linked Services Initial
    j d child ys site os (ColdLinked.framed extra (NextChoice.links files owner)) policy _ (Good j) Child q _ K ro words rc
    Built At TestAdapter X eq_refl eq_refl eq_refl Ok Ready Help Entries Private
    (Nested os d child site ys K ro words rc Built Child Ready)).
  intros k' flags words' ctx Miss. exact (External j d child ys site k' flags words' ctx Child Initial Miss os).
Qed.
End Image.
