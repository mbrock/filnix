(** A runtime author can prove the helper contracts without predicting
    which frames the program will register. A call adds private bytes
    only between its stack pointer and its caller's return slot. A
    return restores the registration saved for that caller. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term Semantics.
From Backend Require Import Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectContext SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require Joint NativeEntry BufferedOrigin BufferedEvent FastEvent GenericMiss
  DirectManifest NextChoice DirectProvider SelectLibrary SelectImport.
Local Open Scope Z_scope.

(** A [[getter]] can run in another file without starting a new IR
    call. If the linker supplies no compiled functions, every saved
    caller therefore has the original call and its registered bytes.
    This also holds when the caller passes its arguments in a buffer. *)
Section NoProviders.
Context {count : nat} {files : Fin.t count -> file} {locate : Z -> option (Fin.t count * nat)}
  {units : Fin.t count -> nat} {relocate : Fin.t count -> string -> option Z}
  {V : @views count} {start : Fin.t count} {first : function_call} {extra : list Values.ptr}.
Let links := NextChoice.links files (DirectManifest.owner nil).
Let initial := registered_frame (at_file V start).

Lemma unchanged log rest i j D c how :
  explains_extended_roots (extra:=extra) files locate units relocate V links start first log rest i j D c how ->
  (D = initial /\ c = first) /\ Forall (fun r => saved (fst r) = initial /\ parent (fst r) = first) rest.
Proof.
  assert (Absent : forall ge n, links ge n = None).
  { intros ge n. unfold links,NextChoice.links. destruct (find_fn ge n); reflexivity. }
  intro E. induction E; cbn zeta in *.
  1: split; [now split|constructor].
  all: try solve [split; [apply IHE|constructor; apply IHE]].
  all: try solve [destruct IHE as [_ Rest]; inversion Rest; subst; now split].
  all: try match goal with
    | R : context [@BufferedEvent.buffered_call_roots] |- _ => inversion R; subst; cbn zeta in *
    end.
  all: match goal with
    | R : direct_route _ _ _ _ _ _ |- _ => destruct R as [Bad _]
    | R : routes _ _ _ _ _ _ |- _ => destruct R as [Bad _]
    | R : generic_route _ _ _ _ _ _ |- _ => destruct R as [Bad _]
    | R : context [@FastEvent.fast_roots] |- _ => apply FastEvent.grounded in R as (_ & _ & (n & Bad) & _)
    | R : context [@GenericMiss.miss_roots] |- _ => apply GenericMiss.grounded in R as (_ & _ & (n & Bad) & _)
    end; rewrite Absent in Bad; discriminate.
Qed.

Theorem only_entry {i D c how} :
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V links start first i D c how ->
  D = initial /\ c = first.
Proof. intros (log & rest & p & _ & _ & E). exact (proj1 (unchanged _ _ _ _ _ _ _ E)). Qed.
End NoProviders.

Section Stack.
Context {count : nat} {extra : list Values.ptr}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable units : id -> nat.
Variable V : @views count.
Variable providers : list (name * id).
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable start : id.
Variable first : function_call.
Let files := NextChoice.image raw (DirectManifest.owner providers) V.
Let L := NextChoice.links files (DirectManifest.owner providers).
Let root := call_machine first.

(** The external caller may already have registered private bytes above
    the entry stack. The image can add bytes only within the reserve. *)
Definition within D := forall x, private D x ->
  private (registered_frame (at_file V start)) x \/ limit root - stack_slack <= x < stack root + 8.

Definition bounded D c := within D /\ limit (call_machine c) = limit root /\ stack (call_machine c) <= stack root.

Lemma push D c d child base (loan : Z -> Prop) : bounded D c -> base = call_machine c ->
  limit child - stack_slack + 8 <= stack child -> limit child = limit base -> stack child <= stack base ->
  (forall x, private d x <-> private D x \/ (stack child + 8 <= x < stack base + 8 /\ loan x)) ->
  within d /\ limit child = limit root /\ stack child <= stack root.
Proof.
  intros (Older & Same & Top) -> Low Limit High Registered.
  split; [|split; lia]. intros x X. apply Registered in X as [Old|[New _]].
  - exact (Older x Old).
  - right. lia.
Qed.

(** The saved bounds matter on return. A getter keeps its caller's
    registration even though the machine changes files. A library's
    private [[root|roots]] do not change the bounds of a stack frame. *)
Lemma history_with {loader} log rest i caller D c how :
  explains_with (extra:=extra) (loader:=loader) files locate units relocate V L start first log rest i caller D c how ->
  bounded D c /\ Forall (fun fh => bounded (FunctionImage.saved (fst fh)) (parent (fst fh))) rest.
Proof.
  induction 1; cbn zeta in *.
  1: split; [split; [intros x X; left; exact X|split; [reflexivity|apply Z.le_refl]]|constructor].
  all: destruct IHexplains_with as [Now Saved].
  all: try solve [split; [exact Now|constructor; [exact Now|exact Saved]]].
  all: try solve [apply Forall_cons_iff in Saved as [Top Rest]; exact (conj Top Rest)].
  all: split; [|constructor; [exact Now|exact Saved]].
  6: inversion H0; subst; cbn zeta in *.
  1: destruct H1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & (_ & _ & Base & _) & Reg).
  2: destruct H0 as [(_ & _ & _ & _ & _ & _ & _ & Enter & _ & _ & Base & _) Reg].
  3: destruct H0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Base & _) & Enter & Reg).
  4: destruct H0 as [i D origin how p u j q s b xs ys m F thread D' A B w k c Route Ask];
     destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & [(_ & _ & Base & _) _] & _ & _ & Enter) & _ & Reg & _).
  5: destruct H0 as (initial & site & cfg & F & ys & words & fr & Pk & _ & -> & _);
     destruct Pk as (_ & _ & _ & _ & _ & xs & f & symbol & sig & thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
       _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _) _] & Enter & Reg & _).
  6,7,8: match goal with
    | Ask : BufferedOrigin.direct_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Enter & [(_ & _ & Base & _) _] & Reg)
    | Ask : BufferedOrigin.ask _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct Ask as (_ & _ & _ & _ & _ & _ & _ & Enter & [(_ & _ & Base & _) _] & Reg)
    | Ask : BufferedOrigin.generic_ask _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => destruct Ask as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [(_ & _ & Base & _) _] & Enter & Reg)
    end.
  all: match type of Enter with
    | entered _ _ _ => destruct Enter as (_ & Low & _ & _ & _ & Limit & _ & High & _)
    | SelectIndirectLink.entered_generic _ _ _ _ => destruct Enter as (_ & Low & _ & _ & Limit & _ & High & _)
    end.
  all: exact (push _ _ _ _ _ _ Now Base Low Limit High (proj1 (proj2 Reg))).
Qed.
Definition history := @history_with None.

(** The runtime need only consider registrations inside the entry stack
    together with the private bytes that the external caller supplied. *)
Definition on_stack := forall j D, within D -> honest (active_world V j D) (rt (files j)).

Lemma reached_with {loader} i D c how :
  NativeEntry.called_at_with (extra:=extra) (loader:=loader) files locate units relocate V L start first i D c how -> within D.
Proof.
  intros (log & rest & p & _ & _ & Why). exact (proj1 (proj1 (history_with _ _ _ _ _ _ _ Why))).
Qed.
Definition reached := @reached_with None.

Theorem child_with {loader} : on_stack -> Joint.RuntimeAtChild_with (extra:=extra) (loader:=loader) raw units V providers locate relocate start first.
Proof.
  intros Runtime i D origin how p u j q d c A B w _ _ _ Called.
  exact (Runtime j d (reached_with _ _ _ _ Called)).
Qed.
Definition child := @child_with None.

(** Honesty does not resolve a cold getter's helper calls or justify
    borrowing from its caller. The supplier proves those facts separately. *)
Theorem getter i D c how : on_stack ->
  (forall n j q, DirectProvider.check files locate relocate V i n = true -> getter_route files locate i j q n ->
    getter_binding files (active_world V i D) i j n ->
    cold_sites files locate relocate (active_world V i D) (active_world V j D) i (BufferedOrigin.lender c) j q n) ->
  NativeEntry.called_at_roots (extra:=extra) files locate units relocate V L start first i D c how ->
  DirectProvider.contract files locate relocate V i D (BufferedOrigin.lender c).
Proof.
  intros Runtime Cold Called n j q Check Route Bind.
  exact (conj (Runtime j D (reached _ _ _ _ Called)) (Cold n j q Check Route Bind)).
Qed.
End Stack.
