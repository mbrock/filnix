(** Two callers can pass the same arguments but save different values
    on their stacks. We can reuse the proof for the second caller if
    the runtime also protects its saved values. The collector follows
    the same pointers in either case. *)

From Stdlib Require Import List String ZArith Bool.
From Nanofil Require Import Term Syntax Values Memory Ops Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow Amd64Checks
  Amd64NativeHeap Amd64Procedure Amd64File Amd64Published Amd64GetterCold SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Rebinding.
Variables (w : world) (D : footprint).
Local Abbreviation next := (rebind w D).

Lemma traced_same K v o m b : traced w K v o m b <-> traced next K v o m b.
Proof.
  split; intro T; induction T; [apply direct|apply auxiliary|eapply registered|eapply through_shadow|
    apply direct|apply auxiliary|eapply registered|eapply through_shadow]; eassumption.
Qed.

Lemma roots_same K v o m : rooted w K v o m <-> rooted next K v o m.
Proof.
  split; intros (Issued & Marks & R); split; try exact Issued.
  all: split; [|intros b obj B O; apply traced_same; exact (R b obj B O)].
  all: intros k i Held; destruct (Marks k i Held) as [Slot|[Aux|(b & obj & a & Trace & Rest)]];
    [now left|right; now left|right; right; exists b,obj,a; split; [now apply traced_same|exact Rest]].
Qed.

Lemma protected_same s K m arrays v x : protected_word w s K m arrays v x <-> protected_word next s K m arrays v x.
Proof.
  split; intro P; destruct P;
    [apply protect_reserved|apply protect_metadata|apply protect_frame|eapply protect_data|
     eapply protect_pending|eapply (protect_shadow _ _ _ _ _ _ _ u b obj a lw)|
     apply protect_reserved|apply protect_metadata|apply protect_frame|eapply protect_data|
     eapply protect_pending|eapply (protect_shadow _ _ _ _ _ _ _ u b obj a lw)]; eassumption.
Qed.

Lemma apart_same s K m a v : protected_apart w s K m a v <-> protected_apart next s K m a v.
Proof. split; intros A x P; apply A; now apply protected_same. Qed.

Lemma rules_same s K m a v : shadow_rules w s K m a v <-> shadow_rules next s K m a v.
Proof.
  split; intros (R & F & Opaque & Auth & Away); split.
  2,4: split; [exact F|]; split; [exact Opaque|]; split; [exact Auth|]; intros x H P; apply (Away x H); now apply protected_same.
  all: intros l b f S; destruct (R l b f S) as [L H].
  all: split; [exact L|]; intro E; destruct (H E) as (A & P & B);
    split; [exact A|]; split; [|exact B]; intros x X T; apply (P x X); now apply protected_same.
Qed.

(** The caller checks its saved pointers against the same objects
    as its arguments. It can reuse the checks at each call site if
    the runtime still meets its previous obligations. *)
Theorem ready_rebind md c : ready w md c ->
  (exists thread, stack (call_machine c) <= stack thread /\ confined thread c D) ->
  (forall K ro, public_packet w c K ro -> registration (registered_frame w) w c K ro ->
    registration D w c K ro) ->
  ready next md c.
Proof.
  intros R Bound Reg. destruct R as [Init Hist Space Bytes Regions Gen Data Fn Fast Imports Values Stable Store Pointer Locals Inline _].
  constructor; try assumption.
  - destruct Init as [(Member & spec & u & Spec & Label & Mem & State &
      (Place & (K & Heap & Apart & Stack & (Links & Frames & Roots & Slots) & Packet & Cache & Tables & Rules & Protect & Before) & Rest) & Args) Typed].
    split; [|exact Typed]. split; [exact Member|]. exists spec,u.
    refine (conj Spec (conj Label (conj Mem (conj State (conj _ Args))))).
    split; [exact Place|]. split; [|exact Rest]. exists K.
    refine (conj Heap (conj Apart (conj Stack (conj _ (conj Packet (conj Cache (conj Tables _))))))).
    + refine (conj Links (conj Frames (conj _ Slots))). now apply roots_same.
    + split; [now apply rules_same|]. split; [now apply apart_same|]. exact (Reg _ _ Packet Before).
  - destruct Locals. constructor; assumption.
Qed.

(** A runtime helper must leave the caller's bytes alone. It must
    also keep new objects and arrays away from those bytes. When a
    [[getter]] publishes a global, the runtime can choose which other
    objects to keep as long as they too avoid the caller's storage. *)
Record runtime_frame rt : Prop := {
  saved_bytes : forall c n v t, valid_call w n v -> borrows w c n v ->
    call_helper rt n v = Some t -> (forall x, private D x -> ~ lent c x) ->
    frame_unchanged D v t;
  saved_space : forall c n v t K m ro a K' m' ro' a', valid_call w n v -> borrows w c n v ->
    call_helper rt n v = Some t -> represents_memory w v m -> heap_on K m ro a v ->
    represents_memory w t m' -> keeps_heap w K (loans w n v) v t m ro a K' m' ro' a' ->
    separated D K m a v -> separated D K' m' a' t;
  published_space : forall c n v t, valid_call w n v -> borrows w c n v ->
    call_helper rt n v = Some t -> may_publish w n = true ->
    cache_effect w c n v t -> cache_effect next c n v t
}.

Section Link.
Variable rt : linkage.
Hypothesis F : runtime_frame rt.

Lemma kept n v t K m ro a K' m' ro' a' : valid_call w n v -> call_helper rt n v = Some t ->
  represents_memory w v m -> heap_on K m ro a v -> represents_memory w t m' ->
  keeps_heap w K (loans w n v) v t m ro a K' m' ro' a' ->
  keeps_heap next K (loans next n v) v t m ro a K' m' ro' a'.
Proof.
  intros V C H Heap T Keep. pose proof Keep as (Map & Auth & Handles & Rules & Apart & Sep & Private).
  split; [exact Map|]. split; [exact Auth|]. split; [exact Handles|]. split.
  - intros c L S. apply rules_same. apply (Rules c L). now apply rules_same.
  - split.
    + intros c L A. apply apart_same. apply (Apart c L). now apply apart_same.
    + split; [|exact Private]. intros c L.
      exact (saved_space _ F c n v t K m ro a K' m' ro' a' V L C H Heap T Keep).
Qed.

Lemma same_heap n v t : valid_call w n v -> call_helper rt n v = Some t ->
  unchanged w n v t -> unchanged next n v t.
Proof.
  intros V C U K m ro a H Auth Heap. destruct (U K m ro a H Auth Heap) as [T Keep].
  split; [exact T|]. exact (kept _ _ _ _ _ _ _ _ _ _ _ V C H Heap T Keep).
Qed.

Lemma survive n v t K o : valid_call w n v -> call_helper rt n v = Some t ->
  survives w K (represents_memory w) (loans w n v) o v t ->
  survives next K (represents_memory next) (loans next n v) o v t.
Proof.
  intros V C S m ro a H R Heap. apply roots_same in R.
  destruct (S m ro a H R Heap) as [T Keep]. split; [exact T|].
  exact (kept _ _ _ _ _ _ _ _ _ _ _ V C H Heap T Keep).
Qed.

Lemma allocate n v t K aligned : valid_call w n v -> call_helper rt n v = Some t ->
  allocation_effect w K (represents_memory w) (loans w n v) aligned v t ->
  allocation_effect next K (represents_memory next) (loans next n v) aligned v t.
Proof.
  intros V C [Call A]. split; [exact Call|]. intros m ro a H R Heap. apply roots_same in R.
  destruct (A m ro a H R Heap) as (Size & Fresh & Fit & Spare & T & Keep).
  exact (conj Size (conj Fresh (conj Fit (conj Spare (conj T (kept _ _ _ _ _ _ _ _ _ _ _ V C H Heap T Keep)))))).
Qed.

(** Rebinding changes which frame the helper protects. The store and
    both outcomes of a compare-and-swap keep the same returned pair. *)
Lemma update cas : atomic_update w rt cas -> atomic_update next rt cas.
Proof.
  unfold atomic_update. cbv zeta. intros U c v K m ro a b p Input Loan Thread Apart Rules Hist Root Heap Keep Addr Access Stack PAddr Lower.
  apply apart_same in Apart. apply rules_same in Rules. apply roots_same in Root.
  specialize (U c v K m ro a b p Input Loan Thread Apart Rules Hist Root Heap Keep Addr Access Stack PAddr Lower).
  destruct (call_helper rt _ v) as [t|] eqn:C; [|exact U].
  destruct U as (Call & T & Bytes & Result & array & NZ & Same & Keeps).
  refine (conj Call (conj T (conj Bytes (conj Result _)))). exists array. refine (conj NZ (conj Same _)).
  exact (kept _ _ _ _ _ _ _ _ _ _ _ (checked_valid _ _ _ Input) C Hist Heap T Keeps).
Qed.

(** Each helper still implements the same operation. Only publication
    can choose a different set of objects after the operation. *)
Theorem honest_rebind : honest w rt -> honest next rt.
Proof.
  intros H. destruct H as [Data Origins Singleton Opaque Functions Fast Getter Imported Mark Start End Promote Reloc Cursor Return
    Growth Poll Ensure Barrier Alloc Aligned Stops Partial Borrowed Registered Total Stop Stay AStore ACas ARead].
  constructor; try assumption.
  - intros n g flag Row name v t V C. destruct (Imported n g flag Row v t V C) as (Call & Origin & S & Rest).
    refine (conj Call (conj Origin (conj _ Rest))). intro K. exact (survive _ _ _ _ _ V C (S K)).
  - intros v t V C. destruct (Start v t V C) as (Call & Change & Origin & S).
    refine (conj Call (conj Change (conj Origin _))). intro K. exact (survive _ _ _ _ _ V C (S K)).
  - intros v t V C. destruct (End v t V C) as (Call & Change & U).
    exact (conj Call (conj Change (same_heap _ _ _ V C U))).
  - intros v t V C. destruct (Promote v t V C) as (Call & Result & P).
    refine (conj Call (conj Result _)). destruct (reg64_at v RSI =? 0).
    + exact (conj (proj1 P) (same_heap _ _ _ V C (proj2 P))).
    + intros K m ro a xs H Heap Len Words Roots.
      assert (R : packet_roots w K v m xs).
      { destruct Roots as (Auth & Marks & Objects). split; [exact Auth|]. split.
        - intros k i Held. destruct (Marks k i Held) as [[Slot|[Aux|(b & obj & pos & Trace & Rest)]]|Packet];
            [left; now left|left; right; now left|left; right; right; exists b,obj,pos; split; [now apply traced_same|exact Rest]|now right].
        - intros i obj Ki At. destruct (Objects i obj Ki At) as [Trace|Path]; [left; now apply traced_same|now right]. }
      destruct (P K m ro a xs H Heap Len Words R) as (Fresh & Bound & Spare & T & array & Keep).
      split; [exact Fresh|]. split; [exact Bound|]. split; [exact Spare|]. split; [exact T|]. exists array.
      exact (kept _ _ _ _ _ _ _ _ _ _ _ V C H Heap T Keep).
  - intros v t V C. destruct (Reloc v t V C) as (Call & Origin & S & Rest).
    refine (conj Call (conj Origin (conj _ Rest))). intro K. exact (survive _ _ _ _ _ V C (S K)).
  - intros v t V C. destruct (Cursor v t V C) as [Call Advance]. split; [exact Call|].
    intros K m ro a p k Input.
    destruct (Advance K m ro a p k Input) as (Top & b & Aux & B & Raw & Low & x & m' & Result & T & Keep).
    split; [exact Top|].
    destruct Input as (H & _ & Heap & _). exists b. split; [exact Aux|]. split; [exact B|].
    split; [exact Raw|]. split; [exact Low|]. exists x,m'.
    exact (conj Result (conj T (kept _ _ _ _ _ _ _ _ _ _ _ V C H Heap T Keep))).
  - intros v t V C. destruct (Return v t V C) as (Call & U & Rest).
    exact (conj Call (conj (same_heap "filc_prepare_to_return_with_data" _ _ (proj1 V) C U) Rest)).
  - intros v t V C. destruct (Growth v t V C) as (Call & U & Rest).
    exact (conj Call (conj (same_heap _ _ _ V C U) Rest)).
  - intros K v t V C. destruct (Poll K v t V C) as [Call S]. exact (conj Call (survive _ _ _ _ _ V C S)).
  - intros K v t V C. destruct (Ensure K v t V C) as [Call E]. split; [exact Call|].
    intros m ro a obj b Eq H R Heap B O Live. apply roots_same in R.
    destruct (E m ro a obj b Eq H R Heap B O Live) as (Nonzero & T & Keep).
    exact (conj Nonzero (conj T (kept _ _ _ _ _ _ _ _ _ _ _ V C H Heap T Keep))).
  - intros v t V C. destruct (Barrier v t V C) as [Call S]. split; [exact Call|].
    intro K. exact (survive _ _ _ _ _ V C (S K)).
  - intros K v t V C. exact (allocate _ _ _ _ _ V C (Alloc K v t V C)).
  - intros K v t V C. exact (allocate _ _ _ _ _ V C (Aligned K v t V C)).
  - intros c n v t V L C. destruct (Borrowed c n v t V L C) as (M & B & G & Lock & Meta & Frame & Limit & Cache).
    refine (conj M (conj B (conj G (conj Lock (conj Meta (conj Frame (conj Limit _))))))).
    destruct (may_publish w n) eqn:E; [exact (published_space _ F c n v t (checked_valid w n v V) L C E Cache)|].
    unfold cache_effect in Cache |- *. change (may_publish next n) with (may_publish w n). now rewrite E in Cache |- *.
  - intros c n v t Input. exact (saved_bytes _ F c n v t (checked_valid w n v Input)).
  - exact (update false AStore).
  - exact (update true ACas).
Qed.
End Link.
End Rebinding.

(** A runtime that keeps a frame also meets the contract of a caller
    that asks it to keep nothing. We reuse the exact heap witnesses
    that the runtime supplied at publication. *)
Lemma forget_frame w rt : honest w rt -> honest (rebind w empty_frame) rt.
Proof.
  intro H. apply honest_rebind; [|exact H]. constructor.
  - intros c n v t V B C _ x P. contradiction.
  - intros c n v t K m ro a K' m' ro' a' V B C R Map T Keep Sep x P. contradiction.
  - intros c n v t V B C Kind Cache. unfold cache_effect in Cache |- *.
    change (may_publish (rebind w empty_frame) n) with (may_publish w n). rewrite Kind in Cache |- *.
    intros K m ro a R T Data Private A S. apply apart_same in A. apply rules_same in S.
    destruct (Cache K m ro a R T Data Private A S) as (K' & ro' & a' & Ext & Handles & Pairs & Freed & Rules & Heap & Apart & _ & Old).
    exists K',ro',a'. refine (conj Ext (conj Handles (conj Pairs (conj Freed (conj _ (conj Heap (conj _ _))))))).
    + now apply rules_same.
    + now apply apart_same.
    + split; [intros _ x P; contradiction|exact Old].
Qed.
