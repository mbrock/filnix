(** The public entry determines whether a function starts in its own
    body or in an adapter. Both paths must establish the same cursor
    before the image can take another step. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Amd64ProcedureLoop SelectTerms SelectCrossEdge FunctionImage ImageViews.
From Backend Require JointInvariant JointFamilies NextChoice DirectManifest BufferedOrigin PacketRoot LibraryOffer.
From Backend Require Fixed JointFixed Rows.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Image.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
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
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let gates := JointFamilies.Gates (extra:=extra) arms raw locate units relocate V providers library provide marks start first.
Let select := JointFamilies.Select (extra:=extra) raw locate units relocate V providers start first Linked Services (JointFamilies.ptr arms).
Definition adapter := forall i D c p, JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  PacketRoot.adapter c = true -> label_pc (code (files i)) (call_label c) = Some p ->
  JointInvariant.cur (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services i D c BufferedOrigin.ordinary p (call_machine c).
Theorem selection : gates -> Rows.fixed (extra:=extra) (JointFamilies.ptr arms) raw locate units relocate V providers start first Linked Services (JointFamilies.dyn arms) -> JointFamilies.GetOffer (extra:=extra) raw locate units relocate V providers start first ->
  JointFamilies.Helpers raw locate relocate V providers first ->
  Fixed.External (extra:=extra) (arms:=arms) raw locate units relocate V providers library marks start first Linked Services -> adapter -> select.
Proof.
  intros Gates Dynamic Get Helpers Outside Adapt i D c how p Entry At.
  pose proof Gates as (Good & _ & _ & _ & _ & _ & _ & _ & Grants & _).
  pose proof Entry as (Called & _ & Source & _).
  destruct (BufferedOrigin.fixed_buffer c) eqn:B.
  { exact (proj1 (JointFamilies.fixed_rows (extra:=extra) arms _ _ _ _ _ _ _ _ _ _ _ Gates i D c how Called B) Linked Services p Entry At). }
  destruct Source as [Source _].
  pose proof (JointFamilies.bindings arms _ _ _ _ _ _ _ _ _ _ _ Gates i D c how Called B) as Eq. subst how.
  unfold BufferedOrigin.source in Source. rewrite B in Source. destruct (PacketRoot.adapter c) eqn:Kind.
  - exact (Adapt i D c p Entry Kind At).
  - exact (JointFixed.start_fixed (extra:=extra) raw locate units relocate V providers start first Linked Services i D c p
      (Fixed.fixed (extra:=extra) raw locate units relocate V providers library provide marks start first Linked Services Gates Dynamic Get Outside)
      (Good i) Grants Helpers Entry Source At).
Qed.
End Image.
End PrivateRoots.
