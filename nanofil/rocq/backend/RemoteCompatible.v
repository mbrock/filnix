(** The current image check admits packets only at fixed buffers.
    Under that restriction the new return evidence gives callers
    exactly the same offers and return obligations as before. *)
From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Amd64Machine Amd64Procedure Amd64File Gimso SelectTerms SelectRep
  SelectRuntime SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require JointInvariant DirectManifest NextChoice RemoteActual PushPlan Spine
  BufferedOrigin PointerBinding PacketRoot SharedExit PacketDriver RemoteJoint.
Section Image.
Context {extra : list Values.ptr} {count:nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let old := PushPlan.actual (extra:=extra) raw V providers.
Let new := RemoteActual.actual (extra:=extra) raw locate relocate V providers shared.

Lemma same frame prev i caller D c how v : PointerBinding.valid c how ->
  (new frame prev i caller D c how v <-> old frame prev i caller D c how v).
Proof.
  intro Valid. destruct how as [|ys xs]; [reflexivity|].
  destruct (PacketRoot.adapter c) eqn:Adapter.
  - specialize (Valid ltac:(unfold BufferedOrigin.fixed_buffer; now rewrite Adapter,andb_false_r)). discriminate.
  - unfold new,RemoteActual.actual. now rewrite Adapter.
Qed.

Lemma finish rest i D c how : PointerBinding.valid c how ->
  (JointInvariant.finish_by locate first new (shared i D c) rest i D c how <->
   JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c how).
Proof.
  intro Valid. unfold JointInvariant.finish,JointInvariant.finish_by. split; intros Finish v Out;
    specialize (Finish v Out); destruct (locate _) as [[j q]|]; try exact Finish;
    intro Full; destruct (Finish Full) as (frame & prev & tail & Eq & Owner & Resume & Accept & Actual);
    exists frame,prev,tail; do 4 (split; [assumption|]); apply (same _ _ _ _ _ _ _ _ Valid); exact Actual.
Qed.

(** The history premise is the current checker's packet restriction.
    A converted variadic packet would fail that premise. *)
Lemma offer i D j q how c p x u accept :
  (forall log rest k caller B b binding,
    explains_extended_roots (extra:=extra) files locate units relocate V L start first log rest k caller B b binding ->
    PointerBinding.valid b binding) ->
  (JointInvariant.offer_by (extra:=extra) raw locate units relocate V providers start first new i D j q how c p x u accept <->
   JointInvariant.offer (extra:=extra) raw locate units relocate V providers start first i D j q how c p x u accept).
Proof.
  intro History. split; intros Offer log rest v Cross At Parent Entry Prefix;
    destruct (Offer log rest v Cross At Parent Entry Prefix) as (recv & who & d & child & bound & Child & Answer);
    exists recv,who,d,child,bound; split; [exact Child| |exact Child|]; intros t Paid Actual;
    apply (Answer t Paid); apply (same _ _ _ _ _ _ _ _ (History _ _ _ _ _ _ _ Child)); exact Actual.
Qed.

(** The ordinary body keeps the shared exit. Its cursor checks the
    indexed evidence when it suspends for another call. *)
Lemma ordinary ptr Linked Services rest i D c p u :
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c BufferedOrigin.ordinary ->
  JointInvariant.finish (extra:=extra) raw locate V providers first rest i D c BufferedOrigin.ordinary ->
  JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services new
    (shared i D c) i D c BufferedOrigin.ordinary p u ->
  RemoteJoint.body (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared
    rest i D c BufferedOrigin.ordinary p u.
Proof.
  intros Entry Finish Cur. apply RemoteJoint.standard; [exact (PacketDriver.returning (extra:=extra) raw V providers i D c)|
    exact Entry|exact (proj2 (finish _ _ _ _ _ (fun _ => eq_refl)) Finish)|exact Cur].
Qed.
End Image.
