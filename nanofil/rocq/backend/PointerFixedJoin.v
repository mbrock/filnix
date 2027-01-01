(** A fixed caller can reach a function in its own file through either entry.
    The tag comparison chooses which local proof resumes the caller. *)
From Stdlib Require Import String List ZArith Relations.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values.
From Backend Require Import SelectTerms Regs Located SelectDriver SelectRouting FunctionImage ImageViews
  SelectCrossEdge SelectRuntime SelectWindows.
From Backend Require Rows CallerCursor LocalHit LocalMiss LocalBridgeCases ReturnCut JointFamilies
  NextChoice DirectManifest LibraryOffer Amd64Compiled.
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
Let L := NextChoice.links files (DirectManifest.owner providers).
Hypothesis Gates : JointFamilies.BeforeRows (extra:=extra) arms raw locate units relocate V providers library provide marks root first.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let ptr := JointFamilies.ptr arms.
Theorem fixed : Rows.fixed (extra:=extra) ptr raw locate units relocate V providers root first Linked Services ptr.
Proof.
  intros i D c os A md ge w Called Ready Built a route Listing Policy x l pc u Site Cut Machine Tracked On.
  destruct (CallerCursor.item raw locate units relocate V providers library provide marks root first Gates Linked Services i D
    c os a route x l pc u Listing Policy Called Built Site Cut Machine Tracked On)
    as [(ord & eb & off & op & idx & d & p & sig & args & size & cells & need & results & parent & n & lw & g &
      -> & Act & At & Dec & Control & State & Pair & Value & Pin & Global & Own & Found & Find & Facts)|Run].
  2: { eapply settle_by; [|exact Run]. intros last j v _ [Y Out]. exists last. split; [apply rt_refl|].
       split; [exact Y|]. destruct Out as [Normal|[Guard Pending]]; [now left|right; split; [exact Guard|now left]]. }
  destruct Site as (X & Fn & Listed & _).
  destruct l as [[f st locals doom pt] cs m fuel]. pose proof Control as (Doom & _).
  cbn [lc_frame lf_fn lf_doomed] in Fn,Doom. subst f doom.
  pose proof Gates as (All & _ & _ & _ & View & _).
  destruct (All i) as (_ & _ & (out & Build & Lines & Unique) & _).
  change (Amd64Compiled.force_pieces (module_code_allocated md) = Some out) in Build. rewrite Built in Build. injection Build as <-.
  rewrite Lines in Unique.
  assert (Laws : local_objects (fn x) <> [] -> 2^47 <= fst (local_space w) /\ stable w).
  { intro Has. pose proof (nth_error_In _ _ (proj1 (item_facts _ _ X))) as Member.
    destruct (View i) as [High Stable]. split; [exact (High (ex_intro _ _ (conj Member Has)))|exact (Stable (ex_intro _ _ (conj Member Has)))]. }
  assert (Both : forall hit, LocalBridgeCases.residual (extra:=extra) (arms:=arms) raw locate units relocate V providers root first Linked Services i D hit).
  { intros [|].
    - exact (LocalHit.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D).
    - exact (LocalMiss.run raw locate units relocate V providers library provide marks root first Gates Linked Services i D). }
  exact (Both _ _ (ReturnCut.local (extra:=extra) L w ge) os a route c x ord eb off op idx d p sig args size cells need results st locals cs pt m fuel parent u
    Listing Policy Called Laws Built Unique X Listed Act At Dec On Tracked Control State Machine n lw g Pair Value Pin Global Own Found Find Facts eq_refl).
Qed.
End Run.
