(** A library call can go through a [[thunk]] or go straight to the
    helper. Both routes must restore the caller's local objects and leave
    enough space for the declarations that follow the call. *)
From Backend Require BufferedOrigin NextChoice DirectManifest JointFamilies JointInvariant CallerCut
  LiveReturn SendCut LinkedIR History SelectBank SelectLocalPrefix SelectLibraryLocals SelectImportRoots
  SelectInv OpenIR FastRoom PrivateHeap.
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Amd64Machine Amd64Flow SelectTerms SelectRuntime SelectCrossEdge ImageViews Located.
Import ListNotations.
Local Open Scope Z_scope.
Section PrivateRoots.
Context {extra : list Values.ptr}.
Section Receipt.
Context {count:nat}.
Context {arms : JointFamilies.tests count}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Let provider := DirectManifest.owner providers.
Let files := NextChoice.image raw provider V.
Let L := NextChoice.links files provider.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Lemma receive_from start first l site xs o t :
  let n := site_name site in let f := lf_fn (lc_frame l) in
  SendCut.image_facts (extra:=extra) raw V providers locate units relocate start first ->
  JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first i D c how ->
  CallerCut.cut (extra:=extra) raw V providers i D how c l site xs ->
  In (IFunc f) (program A) -> L (env A) n = None ->
  (find_fn (env A) n = None /\ external_target (env A) n = true /\ is_free_name n = false) ->
  (OpenIR.E_roots extra) (env A) site xs (lc_mem l) o t ->
  LinkedIR.accepted (LinkedIR.E_link_roots extra L) (env A) site xs (lc_mem l) o t /\ History.paid w (lc_mem l) t /\
  SelectLibraryLocals.scoped (SelectImportRoots.waiting_calls l site) (lc_mem l) t /\
  SelectInv.balance w true c (lc_frame l) (lc_callers l) t /\
  (local_objects f <> [] -> SelectLocalPrefix.declarations (site_rest site) <> [] -> forall low z,
    fst (local_space w) <= low -> SelectLocalSpace.room (low,snd (local_space w)) (lc_mem l) z ->
    SelectLocalSpace.room (low,snd (local_space w)) t z).
Proof.
  intros n f G Entry Cut Member Miss Target Safe.
  pose proof G as (_ & _ & _ & Targets & Laws & _).
  destruct (SendCut.live_from (extra:=extra) raw V providers i locate units relocate start first D c how
    l site xs G Entry Cut Target) as (_ & _ & Live).
  pose proof (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Safe) as Small.
  assert (Accepted : LinkedIR.accepted (LinkedIR.E_link_roots extra L) (env A) site xs (lc_mem l) o t).
  { split; [exists O; exact (conj Miss Safe)|exact (proj2 (LinkedIR.accept_library _ _ _ _ _ _ Small))]. }
  assert (Paid : History.paid w (lc_mem l) t).
  { split; [exact (proj2 (LinkedIR.library_rows _ _ _ _ _ _ Small))|].
    intros origin ls _ Spare High Stable lo z Start N Room.
    exact (SelectBank.library_reserved _ _ _ _ _ _ _ _ _ _ Small (Z.le_trans _ _ _ High Start) (Spare High Stable lo z Start N Room)). }
  pose proof (LiveReturn.pop (extra:=extra) raw V providers i D c l site xs o t Targets Live Accepted Paid) as Receipt.
  destruct (LiveReturn.resume (extra:=extra) raw V providers i D c l site xs o t Live Receipt) as [Bank Keep].
  repeat (split; [assumption|]). intros Has _.
  apply (FastRoom.pending c w _ _ Paid); [apply (proj1 (Laws i))|apply (proj2 (Laws i))]; eexists; split; eassumption.
Qed.
Definition receive library provide marks start first l site xs o t
    (G : SendCut.named (extra:=extra) (arms:=arms) raw V providers locate units relocate library provide marks start first) :=
  receive_from start first l site xs o t (SendCut.named_image _ _ _ _ _ _ _ _ _ _ _ G).
End Receipt.
End PrivateRoots.
