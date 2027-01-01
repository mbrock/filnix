(** A generic call can return a value or stop at the argument reporter.
    On return the caller consumes the receipt for its own site. On
    refusal the machine keeps running with the original caller's IR. *)
From Stdlib Require Import List String ZArith.
From Nanofil Require Import Term Syntax Semantics ExternalMachine.
From Backend Require Import Asm Plan Amd64Machine Amd64File Amd64ProcedureLoop Gimso SelectTerms
  SelectRuntime SelectRep SelectCrossEdge SelectDriver SelectIndirectLink SelectRouting FunctionImage
  ImageViews ImageExtended Located OpenLocated.
From Backend Require DirectManifest NextChoice JointFamilies JointInvariant JointPolicy RemoteConsumer
  BufferedOrigin GenericMiss RemoteShort RemoteActivation BackingCarry PointerVisit PointerPath
  Refusal RemoteJoint Push SharedExit CallerMiss ImagePolicy LocalNested LiveReturn LinkedIR
  SelectCrossProtect Receipt Joint SelectDynamicForm FixedActivation ProviderCursor BufferEntry
  SelectRun Regs Amd64Compiled.
Import ListNotations.
Local Open Scope Z_scope.
Section Image.
Context {extra : list Values.ptr} {count:nat} {arms : JointFamilies.tests count}.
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
Let E := LinkedIR.E_link_roots extra L.
Variable Linked : image_linked files locate units relocate.
Variable Services : direct_services files locate V.
Let ptr := JointFamilies.ptr arms.
Let portable := RemoteConsumer.portable (extra:=extra) raw V providers.
Let shared := SharedExit.at_label (extra:=extra) raw V providers.
Let inv := RemoteJoint.inv (extra:=extra) ptr raw locate units relocate V providers start first Linked Services shared.
Let entry := JointInvariant.entry (extra:=extra) raw locate units relocate V providers start first.
Hypothesis Good : forall i, built (files i).
Hypothesis Initial : FixedActivation.admission (at_file V start) (files start) first.
Variable i : id.
Variable D : footprint.
Variable c : function_call.
Variable how : BufferedOrigin.binding.
Let A := files i.
Let w := active_world V i D.
Let mode := JointPolicy.mode (private:=extra) raw locate units relocate V providers i D how
  (JointInvariant.policy_by (extra:=extra) ptr raw locate units relocate V providers start first portable i D) Linked (Services i).

(** Only a short packet needs the checked comparison. A generic-only
    object has no fast tag that could have matched the call. *)
Definition checked j a site := exists tag result,
  (forall t need ws res, Abi.public_object (call_function a) = Some (FastAndGeneric t need ws res) -> t <> tag) /\
  SelectDynamicForm.path_facts (program (files j)) tag (site_args site) result (site_name site) (call_function a).
Lemma stop_with {loader} p u j q d a site cfg F :
  JointInvariant.entry_with (loader:=loader) (extra:=extra) raw locate units relocate V providers start first i D c how ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  checked j a site -> (List.length (site_args site) < List.length (fn_params (call_function a)))%nat ->
  PointerPath.path files locate relocate j c q (call_machine a).
Proof.
  intros [(log & rest & pc & _ & _ & Why) _] Ask (tag & result & Miss & Facts).
  pose proof (RemoteActivation.initial raw V providers start first Initial) as Back.
  exact (RemoteShort.refused files locate relocate j c units V L i p u q D how d a site cfg F tag result
    Linked Services (Good j) (proj1 (BackingCarry.carried_with files V _ _ _ _ _ _ _ _ _ _ _ _ _ Back Why)) Ask Miss Facts).
Qed.
Definition stop := @stop_with None.

(** Every explanation of a refusal must justify the same machine
    steps. A visit cannot return from the provider's body. *)
Theorem refused log rest p u j q v :
  Push.crossing files locate relocate start first (BufferedOrigin.lender first) log i p u j q v -> entry i D c how ->
  (forall d a site cfg F, GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
    (List.length (site_args site) < List.length (fn_params (call_function a)))%nat -> checked j a site) ->
  Push.refused (extra:=extra) files locate relocate V L inv i p u j q v rest D c how.
Proof.
  intros (_ & _ & _ & op & suf & args & h & Here & Step) Entry Test receive (d & a & site & cfg & F & Ask & Trap & _).
  pose proof (proj1 (proj1 (Refusal.only_short _ _ _ _ _) Trap)) as Short.
  pose proof (stop _ _ _ _ _ _ _ _ _ Entry Ask (Test _ _ _ _ _ Ask Short) Short) as Path.
  destruct Ask as (Line & _ & Route & _ & _ & xs & f & symbol & sig & thread & Reach & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & Raw & _).
  rewrite Line in Here. injection Here as <- <- <-.
  change (step files locate relocate i p h generic_line u = Some (next j q (Some (into i p u j q)),v)) in Step.
  unfold step in Step. rewrite Route in Step. unfold enter_local in Step. destruct (_ && _)%bool; [|discriminate]. injection Step as <-.
  assert (Ne : i <> j).
  { unfold foreign in Route. destruct (destination _ _ _ _ _ _) as [[k r]|]; [|discriminate]. destruct (Fin.eq_dec i k); [discriminate|]. congruence. }
  right. split; [exact Ne|]. rewrite Raw in Path.
  destruct (PointerVisit.visit (extra:=extra) raw locate relocate V providers first ((Suspend i (S p) D c receive,how)::rest)
    j i D c how q _ cfg Path Reach) as (state & Now & Visit).
  exists state. split; [exact Now|]. intros r t Here. destruct (Visit r t Here) as [Observe Steps]. split; [|exact Steps].
  intro Full. destruct (Observe Full) as (Rec & Prog & Out & Back & Access).
  split; [exact Rec|]. split; [exact Prog|]. split; [exact Out|]. split; [|exact Access].
  intros o s args h0 k z y At Move Space.
  destruct (Back o s args h0 k z y At Move Space) as (frame & prev & tail & Eq & Owner & Resume & Accept & _).
  exists frame,prev,tail. do 4 (split; [assumption|]). intro Bad. contradiction.
Qed.

Hypothesis Targets : LocalNested.targets files L.
Hypothesis Flat : forall h j, body_edge files L h j -> needs files L j ->
  forall f, In (IFunc f) (program (files h)) -> local_objects f = [].
Hypothesis Reserve : forall j, needs files L j -> 2^47 <= fst (local_space (shared_world V)) /\ stable (shared_world V).

(** The public exit stays fixed across nested calls. The restart
    rule supplies the next instruction when a return reaches a cut. *)
Theorem cursor os x off l p u j q d a site cfg F cut rep :
  let run := SelectRun.tree (addr A) E (policy_of mode) BufferEntry.owned (shared i D c) (env A) (layout_of (program A)) c cut rep in
  entry i D c how -> stack u <= stack (call_machine c) ->
  Amd64Compiled.force_pieces (Regs.module_code_allocated (program A)) = Some os -> In x (items (program A)) ->
  ptr i os x = true -> p = (SelectDriver.start os x + off)%nat -> nth_error (emitted x) off = Some generic_line ->
  (is_free_name (site_name site) = false -> globals files V (lc_mem l) /\
    ((forall f, In (IFunc f) (program A) -> local_objects f = []) -> LiveReturn.waiting l = []) /\
    LiveReturn.suspended (extra:=extra) raw V providers i D c l site (call_arguments a)) -> call_memory a = lc_mem l ->
  GenericMiss.generic_entry_roots files locate relocate V L extra i p u j q D c how d a site cfg F ->
  ((List.length (site_args site) < List.length (fn_params (call_function a)))%nat -> checked j a site) ->
  ImagePolicy.prefix files locate relocate i c p u ->
  JointPolicy.path (private:=extra) raw V providers i how (JointInvariant.initial raw V providers i c) l ->
  (forall m r t, ImagePolicy.prefix files locate relocate i c r t -> run (cut r) m r t -> run false m r t) ->
  (forall t o z, SelectCrossProtect.slots_at (BufferedOrigin.lender c) t ->
    Receipt.receipt E w (env A) (env (files j)) F d a (address_of (addr A) (S p)) t site o z ->
    Joint.receipt (extra:=extra) raw V providers i D l site (call_arguments a) o z ->
    ImagePolicy.prefix files locate relocate i c (S p) t ->
    exists next, open_lreachable E (env A) (layout_of (program A)) l next /\ run (cut (S p)) next (S p) t) ->
  JointInvariant.cur_by (extra:=extra) ptr raw locate units relocate V providers start first Linked Services portable
    (shared i D c) i D c how p u.
Proof.
  intros run Entry Top Built Member On Eq At Live Mem Ask Test Prefix Path Restart Resume.
  apply ProviderCursor.handoff. split; [exact Prefix|]. exists cut,rep,l. split; [exact Restart|]. split; [exact Path|].
  exact (CallerMiss.transfer_by (extra:=extra) (arms:=arms) raw locate units relocate V providers start first Linked Services
    i D how c portable Good Targets Flat Reserve (shared i D c) cut rep BufferEntry.owned A _ os x off l p u j q d a site cfg F I I
    eq_refl eq_refl Entry (or_intror eq_refl) Top Built Member On Eq At Live Mem Ask
    (fun H => stop _ _ _ _ _ _ _ _ _ Entry Ask (Test H) H) Resume).
Qed.
End Image.
