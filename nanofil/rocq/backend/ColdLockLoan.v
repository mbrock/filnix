(** A [[getter]] in another file takes the initialization lock, fills in
    a table and releases the lock. The runtime does both lock steps on
    the stack of the function that asked for the table. Who promises
    that the runtime may use that stack?

    [ColdLoan] answers the question for the relocation helper, which runs
    between the two lock steps. We give the same answer for the lock. The
    image theorem's existing promise shows that the runtime accepts each
    call when the provider defines a function. It says nothing about a
    stack that belongs to another file, so the runtime must promise that
    loan separately. We state one promise, [lends], for all three calls
    and prove that it says exactly what [ColdPolicy.loans_with] asks for. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64Checks Amd64GetterCold Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require DirectManifest DirectProvider NextChoice DirectGrants NativeEntry BufferedOrigin SelectHelper
  SelectExternal StackWindow ImageRoutes ImagePolicy ColdJoint ColdLocks ColdLoan ColdGetter ColdPolicy
  ImageEnvironment Frozen.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## The calls in question

    The provider's listing names three helpers. We use one definition for
    all of them, because the argument about the stack does not depend on
    what the helper does. *)
Definition lock_names := [begin_name; end_name].
Definition request key := ins0 "call" [plt key].

(** Every one of the three names belongs to the runtime, and a file that
    calls it lists it among the services that it requests. *)
Lemma runtime key : In key ColdGetter.helpers -> SelectExternal.runtime_name key = true.
Proof. intros [<-|[<-|[<-|[]]]]; reflexivity. Qed.
Lemma listed A w key r : In key ColdGetter.helpers -> nth_error (code A) r = Some (request key) -> In key (DirectGrants.names A w).
Proof.
  intros Name Line. unfold DirectGrants.names. apply in_flat_map. exists (request key).
  split; [exact (nth_error_In _ _ Line)|]. destruct Name as [<-|[<-|[<-|[]]]]; now left.
Qed.

Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.

(** The caller in file [i] has asked for a table in file [j], and the
    provider has reached its call to the helper [key]. *)
Definition asks key i c j p q u r v := exists log, depth log O /\
  reaches files locate relocate i (BufferedOrigin.lender c) (into i p u j q :: log) j r v /\
  nth_error (code (files j)) r = Some (request key).

(** The arguments make sense to the runtime when memory matches the IR,
    the call obeys the stack rules and the lock is in a legal state. *)
Definition sound key j d v := (exists m, represents_memory (at_file V j) v m) /\
  site (call_machine d) key v /\ coherent v (lock_state (at_file V j) (bytes v) (tls (call_machine d))).

(** The release step makes sense only for a caller that holds the lock.
    The guard says so, and it asks nothing of the other two helpers. The
    proof of the visit supplies it, because the [[getter]] releases only
    a lock that the runtime has just given to it. *)
Definition guard key j d v := helper_input (at_file V j) (call_machine d) key v.

(** Whether the runtime accepts a call does not depend on the lender. We
    pretend that a function of the provider made the call on the same
    machine, and we read the answer from the existing promise. *)
Theorem accepted key j d r v : DirectGrants.guarded_grants files V first locate relocate -> In key ColdGetter.helpers ->
  ColdLoan.defines (files j) -> DirectGrants.frame first (call_machine d) -> nth_error (code (files j)) r = Some (request key) ->
  local_call (code (files j)) (request key) = None -> foreign files locate relocate j (request key) v = None ->
  sound key j d v -> guard key j d v -> valid_call (at_file V j) key v /\
  exists e, In (IFunc (call_function e)) (program (files j)) /\ call_machine e = call_machine d /\ borrows (at_file V j) e key v.
Proof.
  intros Grants Name [g G] Frame Line Local Stay ((m & Memory) & Site & Lock) Guard.
  set (e := mkFunctionCall (call_label d) g [] (call_memory d) (call_machine d)).
  destruct (Grants j e key v m Local Stay (listed _ _ _ _ Name Line) Frame G Memory (or_introl Site) Lock Guard) as [Valid Loan].
  split; [exact Valid|]. exists e. split; [exact G|]. split; [reflexivity|exact Loan].
Qed.

(** The linker excludes a local definition of these names and a transfer
    to another file. The processor therefore enters the runtime. *)
Lemma outside key j r v : built (files j) -> image_linked files locate units relocate -> services_at files locate V j ->
  In key ColdGetter.helpers -> nth_error (code (files j)) r = Some (request key) ->
  local_call (code (files j)) (request key) = None /\ foreign files locate relocate j (request key) v = None.
Proof.
  intros (_ & _ & Comp & _) Linked Services Name Line. apply runtime in Name.
  pose proof (SelectExternal.compiled_external _ _ key Comp Name) as Local. split; [exact Local|].
  pose proof (ImageRoutes.runtime files locate units relocate V j Linked Services r key v Line Local Name) as Here.
  unfold ImagePolicy.leaves in Here. fold (request key) in Here. destruct (foreign _ _ _ _ _ _); [discriminate|reflexivity].
Qed.

(** ## The missing promise

    We state the promise for a set of histories [called] and a set of
    crossings [crossing]. A client can then use the history that its own
    image theorem records, with or without earlier visits to a table. *)
Variable called : id -> footprint -> function_call -> BufferedOrigin.binding -> Prop.
Variable crossing : id -> function_call -> id -> nat -> nat -> machine -> Prop.
Definition calls i D c how j p q u := called i D c how /\ DirectGrants.frame first (call_machine c) /\
  BufferedOrigin.source (active_world V i D) (program (files i)) c how /\ crossing i c j p q u.

(** The runtime lends the stack of the function that asked for the table
    whenever it accepts the call. If the provider defines no function,
    then the existing promise is silent and the runtime must also accept
    the call. *)
Definition lends names := forall i D c how j p q u r key v, calls i D c how j p q u -> In key names ->
  asks key i c j p q u r v -> let d := BufferedOrigin.lender c in sound key j d v -> guard key j d v ->
  (~ ColdLoan.defines (files j) -> valid_call (at_file V j) key v) /\
  (valid_call (at_file V j) key v -> borrows (at_file V j) d key v).

(** A promise for some names covers any shorter list, and two promises
    combine into one. *)
Lemma combine a b names : lends a -> lends b -> incl names (a ++ b) -> lends names.
Proof.
  intros Left Right Known i D c how j p q u r key v Call Name.
  destruct (in_app_or _ _ _ (Known _ Name)) as [Here|Here]; [now apply (Left i D c how)|now apply (Right i D c how)].
Qed.

Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Build : forall j, built (files j).
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Services : forall j, services_at files locate V j.

Theorem permitted names i D c how j p q u r key v : lends names -> incl names ColdGetter.helpers ->
  calls i D c how j p q u -> In key names -> asks key i c j p q u r v ->
  sound key j (BufferedOrigin.lender c) v -> guard key j (BufferedOrigin.lender c) v ->
  valid_call (at_file V j) key v /\ borrows (at_file V j) (BufferedOrigin.lender c) key v.
Proof.
  intros Lend Known Call Name Ask Sound Guard.
  destruct (Lend i D c how j p q u r key v Call Name Ask Sound Guard) as [Accept Loan].
  assert (Valid : valid_call (at_file V j) key v).
  { destruct (ColdLoan.either (files j)) as [Here|Data]; [|exact (Accept Data)].
    destruct Ask as (log & _ & _ & Line). destruct Call as (_ & Frame & _).
    destruct (outside key j r v (Build j) Linked (Services j) (Known _ Name) Line) as [Local Stay].
    rewrite <- (StackWindow.machine_of_lender c) in Frame.
    exact (proj1 (accepted key j _ r v Grants (Known _ Name) Here Frame Line Local Stay Sound Guard)). }
  exact (conj Valid (Loan Valid)).
Qed.

(** The table visit needs the two lock steps and the relocation step at
    each crossing. Both parts follow from the promises above. *)
Theorem locks i D c how j p q u : lends lock_names -> calls i D c how j p q u ->
  ColdLocks.locks raw locate relocate V providers i j D c q p u.
Proof.
  intros Lend Call log r key v m Depth Run Line Name Memory Site Lock Guard. left.
  assert (Ask : asks key i c j p q u r v) by (exists log; split; [exact Depth|split; assumption]).
  assert (Sound : sound key j (BufferedOrigin.lender c) v) by (split; [now exists m|split; assumption]).
  refine (permitted lock_names i D c how j p q u r key v Lend _ Call Name Ask Sound Guard).
  intros k [<-|[<-|[]]]; simpl; auto.
Qed.
Theorem batch i D c how j p q u : lends [SelectHelper.relocator] -> calls i D c how j p q u ->
  ColdJoint.batch raw locate relocate V providers i j D c q p u.
Proof.
  intros Lend Call log r v m Depth Run Line Memory Site Lock.
  refine (permitted [SelectHelper.relocator] i D c how j p q u r _ v Lend _ Call (or_introl eq_refl) _ _ _).
  - intros k [<-|[]]; simpl; auto.
  - exists log. split; [exact Depth|split; assumption].
  - split; [now exists m|split; assumption].
  - discriminate.
Qed.

(** The promise asks for nothing extra. If every such crossing has the
    permissions that [ColdPolicy] wants, then the runtime already keeps
    the promise. *)
Theorem needed : (forall i D c how j p q u, calls i D c how j p q u ->
    ColdLocks.locks raw locate relocate V providers i j D c q p u /\
    ColdJoint.batch raw locate relocate V providers i j D c q p u) -> lends ColdGetter.helpers.
Proof.
  intros All i D c how j p q u r key v Call Name (log & Depth & Run & Line) d ((m & Memory) & Site & Lock) Guard.
  destruct (All i D c how j p q u Call) as [Locks Batch].
  assert (Both : valid_call (at_file V j) key v /\ borrows (at_file V j) d key v).
  { destruct (in_app_or lock_names [SelectHelper.relocator] key Name) as [Here|[<-|[]]].
    - destruct (ColdLocks.pair raw locate units relocate V providers first i j D c q p u (Build j) Linked (Services j) Grants
        (proj1 (proj2 Call)) Locks log r key v m Depth Run Line Here Memory Site Lock Guard) as (_ & Valid & Loan & _).
      exact (conj Valid Loan).
    - exact (Batch log r v m Depth Run Line Memory Site Lock). }
  split; [intros _; exact (proj1 Both)|intros _; exact (proj2 Both)].
Qed.

(** The real helpers receive registers and a stack. They never see which
    function called them. A contract that reflects this fact lends to any
    two callers with the same machine alike. Then a provider with at
    least one function needs no further promise. *)
Theorem by_machine names : incl names ColdGetter.helpers ->
  (forall j key a b v, In key names -> call_machine a = call_machine b ->
    borrows (at_file V j) a key v -> borrows (at_file V j) b key v) ->
  (forall j r key, In key names -> nth_error (code (files j)) r = Some (request key) -> ColdLoan.defines (files j)) ->
  lends names.
Proof.
  intros Known Same Own i D c how j p q u r key v (_ & Frame & _) Name (log & _ & _ & Line) d Sound Guard.
  destruct (outside key j r v (Build j) Linked (Services j) (Known _ Name) Line) as [Local Stay].
  rewrite <- (StackWindow.machine_of_lender c) in Frame.
  destruct (accepted key j _ r v Grants (Known _ Name) (Own j r key Name Line) Frame Line Local Stay Sound Guard)
    as (Valid & e & _ & Machine & Loan).
  split; [intros _; exact Valid|intros _; exact (Same j key e d v Name Machine Loan)].
Qed.
End Image.

(** ## The premise of the table policy

    [ColdPolicy] asks for permission only where its checker accepted the
    table and the cache was empty. We describe those crossings once and
    then build its premise. *)
Section Policy.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable units : id -> nat.
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.

Definition tables i (c : function_call) j p q u := let line n := request (DirectProvider.sym_of n) in
  exists n g a its, ColdGetter.check files locate relocate V T data hs s frames gs i n = Some (j,q,g,a,its) /\
  nth_error (code (files i)) p = Some (line n) /\ foreign files locate relocate i (line n) u = Some (j,q) /\
  ImagePolicy.prefix files locate relocate i c p u /\ SelectHelper.miss u g.

Variable called : id -> footprint -> function_call -> BufferedOrigin.binding -> Prop.
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Build : forall j, built (files j).
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Services : forall j, services_at files locate V j.

(** The left side repeats the body of [ColdPolicy.loans_with] for an
    arbitrary history. Both directions hold, so the promise is the exact
    content of that premise once the image is built and linked. *)
Theorem exact : (forall i D c how, called i D c how -> DirectGrants.frame first (call_machine c) ->
    BufferedOrigin.source (active_world V i D) (program (files i)) c how ->
    forall j q p u n g a its, ColdGetter.check files locate relocate V T data hs s frames gs i n = Some (j,q,g,a,its) ->
    nth_error (code (files i)) p = Some (request (DirectProvider.sym_of n)) ->
    foreign files locate relocate i (request (DirectProvider.sym_of n)) u = Some (j,q) ->
    ImagePolicy.prefix files locate relocate i c p u -> SelectHelper.miss u g ->
    ColdLocks.locks raw locate relocate V providers i j D c q p u /\ ColdJoint.batch raw locate relocate V providers i j D c q p u) <->
  lends raw locate relocate V providers first called tables ColdGetter.helpers.
Proof.
  split.
  - intro All. apply (needed raw locate units relocate V providers first called tables Grants Build Linked Services).
    intros i D c how j p q u (Called & Frame & Source & n & g & a & its & Check & Line & Away & Prefix & Miss).
    exact (All i D c how Called Frame Source j q p u n g a its Check Line Away Prefix Miss).
  - intros Lend i D c how Called Frame Source j q p u n g a its Check Line Away Prefix Miss.
    assert (Call : calls raw V providers first called tables i D c how j p q u).
    { split; [exact Called|]. split; [exact Frame|]. split; [exact Source|]. exists n,g,a,its. repeat (split; [assumption|]). exact Miss. }
    assert (Part : forall names, incl names ColdGetter.helpers ->
      lends raw locate relocate V providers first called tables names).
    { intros names Known. apply (combine _ _ _ _ _ _ _ _ _ _ _ Lend Lend). intros k Here. apply in_or_app. left. now apply Known. }
    split; [eapply locks|eapply batch]; try eassumption; apply Part.
    + intros k [<-|[<-|[]]]; simpl; auto.
    + intros k [<-|[]]; simpl; auto.
Qed.
End Policy.

(** ## The rule for a recorded history

    A history may contain earlier visits to relocated tables. The loader's
    snapshot explains those visits, and the same rule serves every choice
    of snapshot. *)
Section Rule.
Context {count : nat} {extra : list Values.ptr}.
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
Variable T : ImageEnvironment.table.
Variable data : list Frozen.object.
Variable hs : list Frozen.handle.
Variable s : Frozen.store.
Variable frames : list Frozen.frame.
Variable gs : list Frozen.global.
Let crossing := tables raw locate relocate V providers T data hs s frames gs.
Let past loader := NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first.
Hypothesis Grants : DirectGrants.guarded_grants files V first locate relocate.
Hypothesis Build : forall j, built (files j).
Hypothesis Linked : image_linked files locate units relocate.
Hypothesis Services : forall j, services_at files locate V j.

Theorem loans_with loader : lends raw locate relocate V providers first (past loader) crossing ColdGetter.helpers ->
  ColdPolicy.loans_with (extra:=extra) (loader:=loader) raw locate units relocate V providers start first T data hs s frames gs.
Proof. exact (proj2 (exact raw locate units relocate V providers first T data hs s frames gs (past loader) Grants Build Linked Services)). Qed.

(** Without a snapshot, [ColdLoan.relocation_loans] already states the
    part of the promise that concerns the relocation helper. *)
Theorem loans : lends raw locate relocate V providers first (past None) crossing lock_names ->
  ColdLoan.relocation_loans (extra:=extra) raw locate units relocate V providers start first crossing ->
  ColdPolicy.loans (extra:=extra) raw locate units relocate V providers start first T data hs s frames gs.
Proof.
  intros Lock Move. apply loans_with. apply (combine _ _ _ _ _ _ _ _ lock_names [SelectHelper.relocator] _ Lock); [|exact (incl_refl _)].
  intros i D c how j p q u r key v (Called & Frame & Source & Cross) [<-|[]] Ask d Sound _.
  exact (Move i D c how j p q u r v Called Frame Source Cross Ask Sound).
Qed.
End Rule.
