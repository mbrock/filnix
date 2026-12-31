(** A runtime author can prove the helper contracts without predicting
    which frames the program will register. A call adds private bytes
    only between its stack pointer and its caller's return slot. A
    return restores the registration saved for that caller. *)
From Stdlib Require Import List String ZArith Lia.
From Stdlib Require Fin.
From Nanofil Require Import Term.
From Backend Require Import Amd64Machine SelectRep SelectTerms SelectRuntime
  SelectContext SelectCrossEdge FunctionImage ImageViews ImageExtended.
From Backend Require Joint NativeEntry BufferedOrigin BufferedEvent FastEvent GenericMiss
  DirectManifest NextChoice DirectProvider SelectLibrary SelectImport.
Local Open Scope Z_scope.

Section Stack.
Context {count : nat}.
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

(** The saved bounds matter on return. In particular, a getter keeps
    its caller's registration even though the machine changes files. *)
Lemma history log rest i caller D c how :
  explains_extended files locate units relocate V L start first log rest i caller D c how ->
  bounded D c /\ Forall (fun fh => bounded (FunctionImage.saved (fst fh)) (parent (fst fh))) rest.
Proof.
  induction 1; cbn zeta in *.
  1: split; [split; [intros x X; left; exact X|split; [reflexivity|apply Z.le_refl]]|constructor].
  all: destruct IHexplains_extended_roots as [Now Saved].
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

(** The runtime need only consider registrations inside the entry stack
    together with the private bytes that the external caller supplied. *)
Definition on_stack := forall j D, within D -> honest (active_world V j D) (rt (files j)).

Lemma reached i D c how : NativeEntry.called_at files locate units relocate V L start first i D c how -> within D.
Proof.
  intros (log & rest & p & _ & _ & Why). exact (proj1 (proj1 (history _ _ _ _ _ _ _ Why))).
Qed.

Theorem child : on_stack -> Joint.RuntimeAtChild raw units V providers locate relocate start first.
Proof.
  intros Runtime i D origin how p u j q d c A B w _ _ _ Called.
  exact (Runtime j d (reached _ _ _ _ Called)).
Qed.

(** Honesty does not resolve a cold getter's helper calls or justify
    borrowing from its caller. The supplier proves those facts separately. *)
Theorem getter i D c how : on_stack ->
  (forall n j q, DirectProvider.check files locate relocate V i n = true -> getter_route files locate i j q n ->
    getter_binding files (active_world V i D) i j n ->
    cold_sites files locate relocate (active_world V i D) (active_world V j D) i (BufferedOrigin.lender c) j q n) ->
  NativeEntry.called_at files locate units relocate V L start first i D c how ->
  DirectProvider.contract files locate relocate V i D (BufferedOrigin.lender c).
Proof.
  intros Runtime Cold Called n j q Check Route Bind.
  exact (conj (Runtime j D (reached _ _ _ _ Called)) (Cold n j q Check Route Bind)).
Qed.
End Stack.
