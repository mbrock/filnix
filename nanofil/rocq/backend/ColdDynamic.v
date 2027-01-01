(** A call can use a variadic function in the same file or a pointer
    to a function in another file. Both paths resume under the loader
    policy that the caller used before the call. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Values.
From Backend Require Import SelectTerms SelectCrossEdge FunctionImage ImageViews.
From Backend Require ColdChosen ColdRequest ColdRows DirectManifest Frozen ImageEnvironment JointFamilies
  LibraryOffer LocalRows LocalRule LocalWords NextChoice ColdCrossing.
From Backend Require PacketLocalJoin PacketFixed PacketPointerRows PacketPointerSegment
  PointerEdge PointerFixedJoin PointerFrames PointerLocal PointerRuntime Rows SendCut.

Section Image.
Context {extra : list ptr} {count : nat} {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable library : id -> LibraryOffer.manifest.
Variable provide : id -> name -> bool.
Variable marks : id -> bool.
Variable start : id.
Variable first : function_call.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable storage : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let loader := Some (ColdRequest.Snapshot T data hs storage frames gs).
Let pointer := JointFamilies.ptr arms.
Let both := JointFamilies.dyn arms.
Let local := LocalRule.arm raw units relocate V providers.
Let actual := ColdCrossing.actual (extra:=extra) raw locate relocate V providers.
Let policy i D := ColdChosen.policy (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs i D pointer actual.
Let rows := ColdRows.dynamic (extra:=extra) (arms:=arms) raw locate units relocate V providers start first T data hs storage frames gs Linked Services.

Lemma local_calls : LocalRule.Gates_by raw locate units relocate V providers marks library provide both ->
  LocalWords.targets raw units relocate V providers local /\ LocalWords.bodies raw units relocate V providers local ->
  rows local.
Proof.
  intros Gates Words. split; [|split].
  - exact (LocalRows.fixed_with (extra:=extra) (loader:=loader) raw locate units relocate V providers marks library provide
      start first Linked Services pointer both Gates Words policy).
  - exact (LocalRows.adapter_with (extra:=extra) (loader:=loader) raw locate units relocate V providers marks library provide
      start first Linked Services pointer both Gates Words policy).
  - exact (LocalRows.buffered_with (extra:=extra) (loader:=loader) raw locate units relocate V providers marks library provide
      start first Linked Services pointer both Gates Words policy).
Qed.

(** The caller uses one inventory for all three entry conventions.
    A call into another file keeps the argument conversion of the
    chosen child. A library call uses the reply for its selected arm. *)
Variable shared : Z -> option string.
Hypothesis Named : SendCut.named_with (loader:=loader) (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first.
Hypothesis Checks : PacketFixed.checks_with (snapshot:=loader) (extra:=extra) (arms:=arms) raw locate units relocate V providers library provide marks start first.
Hypothesis Runtime : forall i os x, pointer i os x = true ->
  PointerRuntime.reached_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Replies : PointerFrames.replies (arms:=arms) (loader:=loader) (extra:=extra) raw locate units relocate V providers start first shared.
Hypothesis Current : forall i D, PacketPointerSegment.current (arms:=arms) raw locate V providers marks i D
  (PacketLocalJoin.mixed raw locate V providers marks i) (fun T _ x => PointerLocal.loaded raw V providers T i x)
  (PacketPointerRows.grant_with (loader:=loader) (extra:=extra) (arms:=arms) raw locate V providers shared i).

Lemma pointers : rows pointer.
Proof.
  assert (Reports : PointerEdge.reports (loader:=loader) (extra:=extra) raw locate relocate V providers actual).
  { split; [exact (proj1 (proj2 (proj2 Named)))|reflexivity]. }
  assert (Ordinary : SendCut.ordinary_by raw V providers (Rows.effect loader extra (NextChoice.links files (DirectManifest.owner providers))) actual).
  { intros frame prev j d child t Exit. exact (Exit eq_refl). }
  split.
  - exact (PointerFixedJoin.fixed_with (loader:=loader) raw locate units relocate V providers library provide marks start first
      Linked Services shared actual Reports Replies Named Checks Ordinary Runtime
      (PointerFixedJoin.inventory (loader:=loader) (arms:=arms) (extra:=extra) raw locate V providers marks shared Current)).
  - exact (PacketPointerRows.packets_with (loader:=loader) raw locate units relocate V providers library provide marks start first
      shared actual Reports Ordinary Replies Named Checks Runtime Current Linked Services).
Qed.

Theorem dynamic : JointFamilies.local arms = local ->
  LocalRule.Gates_by raw locate units relocate V providers marks library provide both ->
  LocalWords.targets raw units relocate V providers local /\ LocalWords.bodies raw units relocate V providers local ->
  rows both.
Proof.
  intros Same Gates Words. unfold both,JointFamilies.dyn. rewrite Same.
  exact (ColdRows.combine (arms:=arms) (extra:=extra) raw locate units relocate V providers start first T data hs storage frames gs
    Linked Services local pointer (local_calls Gates Words) pointers).
Qed.
End Image.
