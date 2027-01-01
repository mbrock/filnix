(** A helper can use the part of the stack its caller lends it. It must
    leave the other bytes in the stack reserve alone. Together with the
    separation of the stack and heap, this rule lets us prove the helper
    contracts once per file, before we know which callers are waiting. *)
From Stdlib Require Import List ZArith Lia.
From Stdlib Require Fin.
From Backend Require Import Amd64Machine Amd64Flow SelectRep SelectTerms SelectRuntime
  SelectCrossEdge ImageViews SelectFootprint.
From Backend Require SelectRebind PacketRoot BufferedOrigin StackWindow LinkedStack
  NextChoice DirectManifest.
Local Open Scope Z_scope.

Section Image.
Context {count : nat} (V : @views count) (start : Fin.t count) (first : function_call).
Let root := call_machine first.
Let entry := at_file V start.
Definition reserved_byte x := limit root - stack_slack <= x < stack root + 8.

(** A helper may map new pages. Outside its loan, even a byte that
    holds no pointer must keep both its value and its mapping. *)
Definition preserves_stack w rt := forall c n v t, valid_call w n v -> borrows w c n v ->
  call_helper rt n v = Some t -> forall x, reserved_byte x -> ~ lent c x ->
  bytes t x = bytes v x /\ mapped t x = mapped v x.

Hypothesis Empty : registered_frame entry = empty_frame.
Hypothesis Space : PacketRoot.stack_space entry (BufferedOrigin.lender first).
Variable D : footprint.
Hypothesis Bound : LinkedStack.within V start first D.

Lemma inside x : private D x -> reserved_byte x.
Proof.
  intro X. destruct (Bound x X) as [Old|Range]; [|exact Range].
  change (private (registered_frame entry) x) in Old. rewrite Empty in Old. contradiction.
Qed.

(** The stack reserve excludes object headers, payloads, shadow arrays,
    atomic boxes and [[handle|handles]]. The same argument applies when
    a helper allocates an object and when a [[getter]] publishes one. *)
Lemma separate v m K ro a : represents_memory entry v m -> heap_on K m ro a v ->
  authorized entry K -> separated D K m a v.
Proof.
  intros Rep Heap Auth x X. pose proof (inside x X) as Range.
  pose proof (Space v m Rep K ro a Heap Auth x) as Apart.
  unfold PacketRoot.stack_end in Apart. rewrite StackWindow.machine_of_lender in Apart.
  unfold reserved_byte,root in Range.
  destruct (Apart ltac:(destruct (PacketRoot.adapter (BufferedOrigin.lender first)); lia)) as [Objects [_ Handles]].
  split; [exact Handles|]. intros b obj Kept At.
  destruct (Objects b obj Kept At) as [Away Rest]. split; [lia|exact Rest].
Qed.

Lemma frame i rt : let w := at_file V i in preserves_stack w rt -> SelectRebind.runtime_frame w D rt.
Proof.
  intros w Keep. constructor.
  - intros c n v t Valid Loan Call Outside x X. exact (Keep c n v t Valid Loan Call x (inside x X) (Outside x X)).
  - intros c n v t K m ro a K' m' ro' a' _ _ _ _ _ Rep [Heap [Auth _]] _.
    exact (separate t m' K' ro' a' Rep Heap Auth).
  - intros c n v t _ _ _ Kind Publish. unfold cache_effect in Publish |- *.
    change (may_publish (rebind w D) n) with (may_publish w n). rewrite Kind in Publish |- *.
    intros K m ro a R T Data Private A S. apply SelectRebind.apart_same in A. apply SelectRebind.rules_same in S.
    destruct (Publish K m ro a R T Data Private A S) as (K' & ro' & a' & Ext & Handles & Pairs & Freed & Rules & Heap & Apart & _ & Old).
    exists K',ro',a'. refine (conj Ext (conj Handles (conj Pairs (conj Freed (conj _ (conj Heap (conj _ _))))))).
    + now apply SelectRebind.rules_same.
    + now apply SelectRebind.apart_same.
    + split; [|exact Old]. intros _.
      apply (separate t m K' ro' a' T); [apply Heap; [reflexivity|intros; now split]|exact (proj1 (proj2 (proj2 (proj2 Rules))))].
Qed.
End Image.

(** At startup the program has not yet registered any private stack
    bytes. [LinkedStack.child] uses the bound on every later registration
    to apply this result across calls, including calls through adapters. *)
Theorem on_stack {count : nat} (raw : Fin.t count -> file) V names start first :
  let files := NextChoice.image raw (DirectManifest.owner names) V in
  registered_frame (at_file V start) = empty_frame ->
  PacketRoot.stack_space (at_file V start) (BufferedOrigin.lender first) ->
  (forall i, honest (at_file V i) (rt (files i))) ->
  (forall i, preserves_stack first (at_file V i) (rt (files i))) ->
  LinkedStack.on_stack raw V names start first.
Proof.
  intros files Empty Space Base Keep i D Bound.
  exact (SelectRebind.honest_rebind _ _ _ (frame V start first Empty Space D Bound i _ (Keep i)) (Base i)).
Qed.
