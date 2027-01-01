(** The owner of a compiled function pointer determines the local file.
    The signature test then selects either its fast or its generic entry. *)
From Stdlib Require Import String List ZArith Lia Relations Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Semantics.
From Backend Require Import SelectTerms Regs Amd64File Amd64AuditCompiler SelectDriver SelectRuntime
  SelectCrossEdge FunctionImage ImageViews SelectLayout SelectWindows.
From Backend Require DirectManifest NextChoice JointFamilies LibraryOffer Sites PacketPointer
  PointerLocal PacketLocalCases PacketLocalHit PacketLocalMiss.
Import ListNotations.
Local Open Scope Z_scope.
Section Run.
Context {extra : list Values.ptr}.
Context {count:nat} {arms:JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Context (raw:id -> file) (locate:Z -> option (id * nat)) (units:id -> nat) (relocate:id -> string -> option Z)
  (V : @views count) (providers:list (name * id)) (library:id -> LibraryOffer.manifest) (provide:id -> name -> bool)
  (marks:id -> bool) (root:id) (first:function_call).
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Variable i : id.
Variable D : footprint.
Let w := active_world V i D.
Let ptr := JointFamilies.ptr arms.
Theorem instruction : PacketPointer.instruction (extra:=extra) (arms:=arms) raw locate units relocate V providers marks root first Linked Services i D PacketPointer.same.
Proof.
  intros c how os a route x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel inner parent u T addr lw cap K ro arrays next before pc
    Listing Policy Called Test Built Unique X Listed Act At Dec On Checked External Reg Low Load Family Indexed Control State Machine Stop Ready Bounds Pair Value
    LocalPath Memory Guard Heap Root (n & Eq & Addr & InNames & Pin & Global & Good & Own & g & Find) Trap Flight.
  subst cap addr. pose proof Gates as (All & _ & _ & _ & View & _).
  pose proof Checked as Rows. unfold Sites.full,Sites.check,Sites.site_ok in Rows.
  do 2 apply andb_true_iff in Rows as [Rows _]. apply andb_true_iff in Rows as [_ Rows].
  rewrite Act,Dec in Rows. cbv zeta in Rows. destruct (Abi.call_signature _ _) eqn:Signature; [|discriminate].
  apply andb_true_iff in Rows as [_ Rows]. apply forallb_forall with (x:=n) in Rows; [|exact InNames].
  destruct (PointerLocal.resolve raw locate V providers marks T ptr i os x _ args sig n lw g D (All i)
    (conj Built (conj X (conj On Checked))) Load Rows ltac:(rewrite <- Low; exact Pin) Own Find) as (Dir & Facts & _).
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has. pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member.
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  assert (Both : forall hit, PacketLocalCases.residual (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D how hit).
  { intros [|].
    - exact (PacketLocalHit.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D how).
    - exact (PacketLocalMiss.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D how). }
  exact (Both _ os a route c inner x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u
    Listing Policy Called Laws Built Unique X Listed Act At Dec On Indexed Ready Control State Machine n lw g Pair Value Pin Global Own Find Dir Facts eq_refl).
Qed.
End Run.
