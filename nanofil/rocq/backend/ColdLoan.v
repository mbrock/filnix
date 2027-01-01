(** A [[getter]] in another file calls the runtime to fill in a table of
    pointers. That call uses the stack of the function that asked for
    the table. Which promise lets the runtime borrow it?

    The image theorem already assumes [DirectGrants.guarded_grants]. It
    covers a helper call in a file when one of that file's own functions
    lends the stack. Here the call sits in the provider's file and the
    lender belongs to the caller's file. We show which half of the
    permission follows from the existing promise, and we state the
    remaining half as [relocation_loans]. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Asm Layout Amd64Machine Amd64Flow Amd64File Amd64Checks Gimso
  SelectTerms SelectRep SelectRuntime SelectCrossEdge FunctionImage ImageViews FileCuts.
From Backend Require DirectManifest NextChoice DirectGrants NativeEntry
  BufferedOrigin SelectHelper StackWindow ColdJoint.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** ## What the existing promise supplies

    We write [relocation] for the one instruction in question. A file
    that contains it lists the relocation helper among the services it
    requests, so the existing promise applies to that file. *)
Definition relocation := ins0 "call" [plt SelectHelper.relocator].

Lemma listed A w r : nth_error (code A) r = Some relocation -> In SelectHelper.relocator (DirectGrants.names A w).
Proof.
  intro Line. unfold DirectGrants.names. apply in_flat_map. exists relocation.
  split; [exact (nth_error_In _ _ Line)|now left].
Qed.

(** A provider can define only data. Nothing in the existing promise
    speaks about such a file, because the promise starts from one of the
    file's functions. *)
Definition defines A := exists f, In (IFunc f) (program A).
Lemma either A : defines A \/ ~ defines A.
Proof.
  unfold defines. induction (program A) as [|x md IH]; [right; intros [f []]|].
  destruct IH as [[f F]|None]; [left; exists f; now right|].
  destruct x; try (right; intros [f [Bad|F]]; [discriminate|apply None; now exists f]).
  left. eexists. now left.
Qed.

Section Image.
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

(** The caller in file [i] has asked for a table in file [j], and the
    provider has reached its call to the relocation helper. The caller's
    physical frame is the one that the runtime borrows. *)
Definition asks i c j p q u r v := exists log, depth log O /\
  reaches files locate relocate i (BufferedOrigin.lender c) (into i p u j q :: log) j r v /\
  nth_error (code (files j)) r = Some relocation.

(** The arguments make sense to the runtime when memory matches the IR,
    the call obeys the stack rules and the lock is in a legal state. *)
Definition sound j d v := (exists m, represents_memory (at_file V j) v m) /\
  site (call_machine d) SelectHelper.relocator v /\
  coherent v (lock_state (at_file V j) (bytes v) (tls (call_machine d))).

(** Whether the runtime accepts the arguments does not depend on the
    lender. We can therefore pretend that a function of the provider
    made the call on the same machine, and read the answer from the
    existing promise. *)
Theorem accepted j d r v : DirectGrants.guarded_grants files V first locate relocate ->
  defines (files j) -> DirectGrants.frame first (call_machine d) -> nth_error (code (files j)) r = Some relocation ->
  local_call (code (files j)) relocation = None -> foreign files locate relocate j relocation v = None ->
  sound j d v -> valid_call (at_file V j) SelectHelper.relocator v /\
  forall f xs, In (IFunc f) (program (files j)) ->
    borrows (at_file V j) (mkFunctionCall (call_label d) f xs (call_memory d) (call_machine d)) SelectHelper.relocator v.
Proof.
  intros Grants [g G] Frame Line Local Stay ((m & Memory) & Site & Lock).
  assert (All : forall f xs, In (IFunc f) (program (files j)) ->
    valid_call (at_file V j) SelectHelper.relocator v /\
    borrows (at_file V j) (mkFunctionCall (call_label d) f xs (call_memory d) (call_machine d)) SelectHelper.relocator v).
  { intros f xs F. apply (Grants j (mkFunctionCall (call_label d) f xs (call_memory d) (call_machine d)) SelectHelper.relocator v m);
      try assumption; [exact (listed _ _ _ Line)|now left|discriminate]. }
  split; [exact (proj1 (All g [] G))|]. intros f xs F. exact (proj2 (All f xs F)).
Qed.

(** ## The missing promise

    The runtime owes a loan to a function of another file. We name the
    crossings that need it with a condition [crossing], so that a caller
    of these theorems can restrict the promise to the getters that its
    own checker accepts. When the provider defines no function, the
    runtime must also say that it accepts the arguments. *)
Variable crossing : id -> function_call -> id -> nat -> nat -> machine -> Prop.
Definition relocation_loans := forall i D c how j p q u r v,
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  DirectGrants.frame first (call_machine c) ->
  BufferedOrigin.source (active_world V i D) (program (files i)) c how ->
  crossing i c j p q u -> asks i c j p q u r v -> sound j (BufferedOrigin.lender c) v ->
  (~ defines (files j) -> valid_call (at_file V j) SelectHelper.relocator v) /\
  (valid_call (at_file V j) SelectHelper.relocator v ->
    borrows (at_file V j) (BufferedOrigin.lender c) SelectHelper.relocator v).

(** The image proof knows how execution reached the caller, where its
    frame lies and where its arguments came from. Together with the two
    promises, these facts give the permission that the visit asks for. *)
Theorem batch i D c how j q p u : DirectGrants.guarded_grants files V first locate relocate -> relocation_loans ->
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  DirectGrants.frame first (call_machine c) ->
  BufferedOrigin.source (active_world V i D) (program (files i)) c how -> crossing i c j p q u ->
  built (files j) -> image_linked files locate units relocate -> services_at files locate V j ->
  ColdJoint.batch raw locate relocate V providers i j D c q p u.
Proof.
  intros Grants Missing Called Frame Source Cross Build Linked Services log r v m Depth Run Line Memory Site Lock.
  destruct (ColdJoint.outside raw locate units relocate V providers j r v Build Linked Services Line) as [Local Stay].
  assert (Sound : sound j (BufferedOrigin.lender c) v) by (split; [now exists m|split; assumption]).
  destruct (Missing i D c how j p q u r v Called Frame Source Cross
    (ex_intro _ log (conj Depth (conj Run Line))) Sound) as [Accept Lend].
  assert (Valid : valid_call (at_file V j) SelectHelper.relocator v).
  { destruct (either (files j)) as [Here|Data]; [|exact (Accept Data)].
    refine (proj1 (accepted j (BufferedOrigin.lender c) r v Grants Here _ Line Local Stay Sound)).
    now rewrite StackWindow.machine_of_lender. }
  exact (conj Valid (Lend Valid)).
Qed.

(** The promise asks for nothing extra. If the permission holds at
    every such crossing, then the runtime already keeps the promise. *)
Theorem needed : (forall i D c how j q p u,
    NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
    DirectGrants.frame first (call_machine c) ->
    BufferedOrigin.source (active_world V i D) (program (files i)) c how -> crossing i c j p q u ->
    ColdJoint.batch raw locate relocate V providers i j D c q p u) -> relocation_loans.
Proof.
  intros All i D c how j p q u r v Called Frame Source Cross (log & Depth & Run & Line) ((m & Memory) & Site & Lock).
  destruct (All i D c how j q p u Called Frame Source Cross log r v m Depth Run Line Memory Site Lock) as [Valid Loan].
  split; [intros _; exact Valid|intros _; exact Loan].
Qed.

(** ## A runtime that reads only the machine

    The real helper receives registers and a stack. It never sees which
    function called it. A contract that reflects this fact lends to any
    two callers with the same machine alike. Then a provider with at
    least one function needs no further promise. *)
Definition reads_machine w := forall a b v, call_machine a = call_machine b ->
  borrows w a SelectHelper.relocator v -> borrows w b SelectHelper.relocator v.

Theorem by_machine : DirectGrants.guarded_grants files V first locate relocate ->
  (forall j, built (files j)) -> image_linked files locate units relocate -> (forall j, services_at files locate V j) ->
  (forall j, reads_machine (at_file V j)) ->
  (forall j r, nth_error (code (files j)) r = Some relocation -> defines (files j)) -> relocation_loans.
Proof.
  intros Grants Build Linked Services Same Own i D c how j p q u r v _ Frame _ _ (log & _ & _ & Line) Sound.
  destruct (ColdJoint.outside raw locate units relocate V providers j r v (Build j) Linked (Services j) Line) as [Local Stay].
  rewrite <- (StackWindow.machine_of_lender c) in Frame.
  destruct (accepted j _ r v Grants (Own j r Line) Frame Line Local Stay Sound) as [Valid Loan].
  split; [intros _; exact Valid|intros _]. destruct (Own j r Line) as [g G].
  refine (Same j (mkFunctionCall (call_label (BufferedOrigin.lender c)) g [] (call_memory (BufferedOrigin.lender c))
    (call_machine (BufferedOrigin.lender c))) (BufferedOrigin.lender c) v eq_refl (Loan g [] G)).
Qed.
End Image.
