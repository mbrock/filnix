(** Could the loan for a relocated table follow from an honest runtime and
    [DirectGrants.guarded_grants]? It cannot. We take any image that reaches
    the helper call and build a stricter runtime contract. It is still
    honest, it still keeps [DirectGrants.guarded_grants], and it refuses
    the loan. It answers as before about every other helper and about
    every function of the file that makes the call.

    The argument needs one general fact. A runtime contract uses
    [valid_call] and [borrows] only to decide which calls it covers, so a
    runtime that meets the contract for more calls meets it for fewer. *)
From Stdlib Require Import List String ZArith Bool.
From Stdlib Require Fin.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Asm Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Checks
  Amd64File SelectTerms SelectHeap SelectFootprint SelectRep SelectRuntime ImageViews.
From Backend Require Import SelectCrossEdge FunctionImage FileCuts.
From Backend Require ViewTransport SelectHelper DirectManifest NextChoice DirectGrants BufferedOrigin ColdJoint ColdLoan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.
(** ## Covering fewer calls

    We put the old and the new contract side by side as two views of one
    world. The lemmas in [ViewTransport] then carry the facts about frames,
    roots and shadow words from one contract to the other. *)
Definition cases {X} (a b : X) (i : Fin.t 2) := if Fin.eqb i (Fin.F1 : Fin.t 2) then a else b.
Definition pair_of w valid lend : @views 2 := Views w (cases (valid_call w) valid) (cases (borrows w) lend)
  (fun _ => data_cache w) (fun _ => imported_data_names w) (fun _ => origin_table w)
  (fun _ _ _ => iff_refl _) (fun _ _ _ _ => iff_refl _).
Definition one : Fin.t 2 := Fin.F1.
Definition two : Fin.t 2 := Fin.FS Fin.F1.
Lemma unrevised w valid lend : active_world (pair_of w valid lend) one (registered_frame w) = w.
Proof. destruct w. reflexivity. Qed.
Section Revise.
Variable w : world.
Variable valid : string -> machine -> Prop.
Variable lend : function_call -> string -> machine -> Prop.
Let both := pair_of w valid lend.
Definition revised := active_world (pair_of w valid lend) two (registered_frame w).
Local Abbreviation old := (active_world both one (registered_frame w)).
Hypothesis Lend : forall c n v, lend c n v -> borrows w c n v.

Lemma away i j s K m a v : protected_apart (active_world both i (registered_frame w)) s K m a v ->
  protected_apart (active_world both j (registered_frame w)) s K m a v.
Proof. intros A x X. apply A. eapply ViewTransport.protect. exact X. Qed.
Lemma rules i j s K m a v : shadow_rules (active_world both i (registered_frame w)) s K m a v ->
  shadow_rules (active_world both j (registered_frame w)) s K m a v.
Proof.
  intros (R & F & Opaque & Auth & Away). split.
  2: { split; [exact F|]. split; [exact Opaque|]. split; [exact Auth|]. intros x H X. apply (Away x H). eapply ViewTransport.protect. exact X. }
  intros l d f S. destruct (R l d f S) as [L H]. split; [exact L|]. intro E. destruct (H E) as (A & Q & B).
  split; [exact A|]. split; [|exact B]. intros x X T. apply (Q x X). eapply ViewTransport.protect. exact T.
Qed.
Lemma keeps K n u v t m ro a K' m' ro' a' : keeps_heap old K (loans old n u) v t m ro a K' m' ro' a' ->
  keeps_heap revised K (loans revised n u) v t m ro a K' m' ro' a'.
Proof.
  intros (Map & Auth & Handles & Rules & Apart & Sep & Private).
  split; [exact Map|]. split; [exact Auth|]. split; [exact Handles|]. split; [|split; [|split]].
  - intros c L S. exact (rules one two _ _ _ _ _ (Rules c (Lend _ _ _ L) (rules two one _ _ _ _ _ S))).
  - intros c L S. exact (away one two _ _ _ _ _ (Apart c (Lend _ _ _ L) (away two one _ _ _ _ _ S))).
  - intros c L. exact (Sep c (Lend _ _ _ L)).
  - intros c L. exact (Private c (Lend _ _ _ L)).
Qed.
Lemma roots K v o m : rooted revised K v o m -> rooted old K v o m.
Proof.
  intros (Issued & Marks & R). split; [exact Issued|]. split.
  - intros k i Held. eapply ViewTransport.mark. exact (Marks k i Held).
  - intros b obj B O. eapply ViewTransport.trace. exact (R b obj B O).
Qed.
Lemma heap n v t : unchanged old n v t -> unchanged revised n v t.
Proof. intros U K m ro a H Auth Heap. destruct (U K m ro a H Auth Heap) as [T Keep]. exact (conj T (keeps _ _ _ _ _ _ _ _ _ _ _ _ Keep)). Qed.
Lemma survive n u v t K o : survives old K (represents_memory w) (loans old n u) o v t ->
  survives revised K (represents_memory w) (loans revised n u) o v t.
Proof. intros S m ro a H R Heap. destruct (S m ro a H (roots _ _ _ _ R) Heap) as [T Keep]. exact (conj T (keeps _ _ _ _ _ _ _ _ _ _ _ _ Keep)). Qed.
Lemma allocate n u v t K aligned : allocation_effect old K (represents_memory w) (loans old n u) aligned v t ->
  allocation_effect revised K (represents_memory w) (loans revised n u) aligned v t.
Proof.
  intros [Call A]. split; [exact Call|]. intros m ro a H R Heap.
  destruct (A m ro a H (roots _ _ _ _ R) Heap) as (Size & Fresh & Fit & Spare & T & Keep).
  exact (conj Size (conj Fresh (conj Fit (conj Spare (conj T (keeps _ _ _ _ _ _ _ _ _ _ _ _ Keep)))))).
Qed.
Lemma cache c n v t : cache_effect old c n v t -> cache_effect revised c n v t.
Proof.
  unfold cache_effect. change (may_publish revised n) with (may_publish old n). destruct (may_publish old n); [|exact (fun x => x)].
  intros Cache K m ro a R T Data Private A S.
  destruct (Cache K m ro a R T Data Private (away two one _ _ _ _ _ A) (rules two one _ _ _ _ _ S))
    as (K' & ro' & a' & Ext & Handles & Pairs & Freed & Rules & Heap & Apart & Rest).
  exists K',ro',a'. exact (conj Ext (conj Handles (conj Pairs (conj Freed (conj (rules one two _ _ _ _ _ Rules)
    (conj Heap (conj (away one two _ _ _ _ _ Apart) Rest))))))).
Qed.

(** The second runtime can refuse a call to the relocation helper that
    the first one never accepted. Everywhere else the two agree. *)
Variable rt : linkage.
Variable call : string -> machine -> option machine.
Variable stop : string -> machine -> option stop_reason.
Let next := mkResumingLinkage (symbol_address rt) call stop (helper_resume rt).
Hypothesis Elsewhere : forall n v, n <> SelectHelper.relocator ->
  call n v = call_helper rt n v.
Hypothesis Covered : forall n v, valid n v -> (valid_call w n v /\
    call n v = call_helper rt n v /\ stop n v = helper_stop rt n v) \/
  (n = SelectHelper.relocator /\ call n v = None /\ stop n v = Some Exhausted).
Lemma same_call n v : n <> SelectHelper.relocator -> valid n v -> valid_call w n v /\
  call n v = call_helper rt n v /\ stop n v = helper_stop rt n v.
Proof. intros Other V. destruct (Covered n v V) as [Same|[E _]]; [exact Same|contradiction]. Qed.

Lemma update cas : atomic_update old rt cas -> atomic_update revised next cas.
Proof.
  unfold atomic_update. cbv zeta. intros U c v K m ro a b p Input Loan Thread Apart Rules Hist Root Heap Keep Addr Access Stack PAddr Lower.
  destruct (same_call (if cas then "filc_strong_cas_ptr_with_manual_tracking" else "filc_store_ptr_atomic_outline") v
    ltac:(destruct cas; discriminate) ltac:(exact (checked_valid revised _ v Input))) as (Valid & Call' & Stop').
  assert (Input' : checked_input old (if cas then "filc_strong_cas_ptr_with_manual_tracking" else "filc_store_ptr_atomic_outline") v)
    by (destruct cas; exact Valid).
  specialize (U c v K m ro a b p Input' (Lend _ _ _ Loan) Thread (away two one _ _ _ _ _ Apart) (rules two one _ _ _ _ _ Rules)
    Hist (roots _ _ _ _ Root) Heap Keep Addr Access Stack PAddr Lower).
  cbn [next call_helper helper_stop]. rewrite Call',Stop'.
  destruct (call_helper rt _ v) as [t|] eqn:C; [|exact U].
  destruct U as (Call & T & Bytes & Result & array & NZ & Same & Keeps).
  refine (conj Call (conj T (conj Bytes (conj Result _)))). exists array. refine (conj NZ (conj Same _)).
  exact (keeps _ _ _ _ _ _ _ _ _ _ _ _ Keeps).
Qed.

Theorem still_honest : honest old rt -> honest revised next.
Proof.
  intro H. destruct H as [Data Origins Singleton Opaque Functions Fast Getter Imported Mark Start End Promote Reloc Cursor Return
    Growth Poll Ensure Barrier Alloc Aligned Stops Partial Borrowed Registered Total Stop Stay AStore ACas ARead].
  assert (Called : forall n v t, valid n v -> call_helper next n v = Some t -> valid_call w n v /\ call_helper rt n v = Some t).
  { intros n v t V C. change (call n v = Some t) in C. destruct (Covered n v V) as [(A & B & _)|(_ & B & _)]; [split; [exact A|congruence]|congruence]. }
  assert (Named : forall n, getter_symbol n <> SelectHelper.relocator) by (intro n; unfold getter_symbol; discriminate).
  assert (Given : forall n v, checked_input revised n v -> valid n v) by (intros n v; exact (checked_valid revised n v)).
  assert (Keep : forall n v, checked_input revised n v -> valid_call w n v -> checked_input old n v).
  { intros n v I V. unfold checked_input in *. destruct (String.eqb _ _); [exact (conj V (proj2 I))|exact V]. }
  constructor; try assumption.
  - intros n g ro E. specialize (Data n g ro E). cbv zeta in Data |- *.
    change (imported_data_names revised) with (imported_data_names old). destruct (existsb _ _); [|exact Data].
    destruct Data as (A & B & C & u & t & o & Call & Rest).
    refine (conj A (conj B (conj C _))). exists u,t,o. refine (conj _ Rest).
    change (call (getter_symbol (name_text n)) u = Some t). rewrite (Elsewhere _ u (Named _)). exact Call.
  - intros n b v m A B C D E F. destruct (Getter n b v m A B C D E F) as (t & Call & Rest). exists t. refine (conj _ Rest).
    change (call (getter_symbol (name_text n)) v = Some t). rewrite (Elsewhere _ v (Named _)). exact Call.
  - intros n g flag Row name v t V C. destruct (Called _ _ _ V C) as [V' C'].
    destruct (Imported n g flag Row v t V' C') as (Call & Origin & S & Rest).
    refine (conj Call (conj Origin (conj _ Rest))). intro K. exact (survive _ _ _ _ _ _ (S K)).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Start v t V' C') as (Call & Change & Origin & S).
    refine (conj Call (conj Change (conj Origin _))). intro K. exact (survive _ _ _ _ _ _ (S K)).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (End v t V' C') as (Call & Change & U).
    exact (conj Call (conj Change (heap _ _ _ U))).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Promote v t V' C') as (Call & Result & P).
    refine (conj Call (conj Result _)). destruct (reg64_at v RSI =? 0).
    + exact (conj (proj1 P) (heap _ _ _ (proj2 P))).
    + intros K m ro a xs H Heap Len Words Roots.
      assert (R : packet_roots old K v m xs).
      { destruct Roots as (Auth & Marks & Objects). split; [exact Auth|]. split.
        - intros k i Held. destruct (Marks k i Held) as [Path|Packet]; [left; eapply ViewTransport.mark; exact Path|now right].
        - intros i obj Ki At. destruct (Objects i obj Ki At) as [Trace|Path]; [left; eapply ViewTransport.trace; exact Trace|now right]. }
      destruct (P K m ro a xs H Heap Len Words R) as (Fresh & Bound & Spare & T & array & Kept).
      split; [exact Fresh|]. split; [exact Bound|]. split; [exact Spare|]. split; [exact T|]. exists array.
      exact (keeps _ _ _ _ _ _ _ _ _ _ _ _ Kept).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Reloc v t V' C') as (Call & Origin & S & Rest).
    refine (conj Call (conj Origin (conj _ Rest))). intro K. exact (survive _ _ _ _ _ _ (S K)).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Cursor v t V' C') as [Call Advance]. split; [exact Call|].
    intros K m ro a p k Input. destruct (Advance K m ro a p k Input) as (Top & b & Aux & B & Raw & Low & x & m' & Result & T & Kept).
    split; [intros c L; exact (Top c (Lend _ _ _ L))|].
    exists b. split; [exact Aux|]. split; [exact B|]. split; [exact Raw|]. split; [exact Low|]. exists x,m'.
    exact (conj Result (conj T (keeps _ _ _ _ _ _ _ _ _ _ _ _ Kept))).
  - intros v t V C. destruct (Called _ _ _ (Given _ _ V) C) as [V' C']. destruct (Return v t (Keep _ _ V V') C') as (Call & U & Rest).
    exact (conj Call (conj (heap _ _ _ U) Rest)).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Growth v t V' C') as (Call & U & Rest).
    exact (conj Call (conj (heap _ _ _ U) Rest)).
  - intros K v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Poll K v t V' C') as [Call S].
    exact (conj Call (survive _ _ _ _ _ _ S)).
  - intros K v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Ensure K v t V' C') as [Call E]. split; [exact Call|].
    intros m ro a obj b Eq H R Heap B O Live.
    destruct (E m ro a obj b Eq H (roots _ _ _ _ R) Heap B O Live) as (Nonzero & T & Kept).
    exact (conj Nonzero (conj T (keeps _ _ _ _ _ _ _ _ _ _ _ _ Kept))).
  - intros v t V C. destruct (Called _ _ _ V C) as [V' C']. destruct (Barrier v t V' C') as [Call S]. split; [exact Call|].
    intro K. exact (survive _ _ _ _ _ _ (S K)).
  - intros K v t V C. destruct (Called _ _ _ V C) as [V' C']. exact (allocate _ _ _ _ _ _ (Alloc K v t V' C')).
  - intros K v t V C. destruct (Called _ _ _ V C) as [V' C']. exact (allocate _ _ _ _ _ _ (Aligned K v t V' C')).
  - intros n R v t V C. destruct (Called _ _ _ V C) as [V' C']. exact (Stops n R v t V' C').
  - intros n R v t V C. destruct (Called _ _ _ V C) as [V' C']. exact (Partial n R v t V' C').
  - intros c n v t V L C. destruct (Called _ _ _ (Given _ _ V) C) as [V' C'].
    destruct (Borrowed c n v t (Keep _ _ V V') (Lend _ _ _ L) C') as (M & B & G & Lock & Meta & Frame & Limit & Cache).
    exact (conj M (conj B (conj G (conj Lock (conj Meta (conj Frame (conj Limit (cache _ _ _ _ Cache)))))))).
  - intros c n v t V L C. destruct (Called _ _ _ (Given _ _ V) C) as [V' C'].
    exact (Registered c n v t (Keep _ _ V V') (Lend _ _ _ L) C').
  - intros n v V R C. destruct (Covered n v (Given _ _ V)) as [(V' & A & B)|(_ & _ & B)]; [|now exists Exhausted].
    change (call n v = None) in C. rewrite A in C. destruct (Total n v (Keep _ _ V V') R C) as [why Halt].
    exists why. change (stop n v = Some why). now rewrite B.
  - intros n v why V C Halt. change (call n v = None) in C. change (stop n v = Some why) in Halt.
    destruct (Covered n v (Given _ _ V)) as [(V' & A & B)|(-> & _ & B)].
    + rewrite A in C. rewrite B in Halt. exact (Stop n v why (Keep _ _ V V') C Halt).
    + rewrite B in Halt. injection Halt as <-. now right.
  - exact (update false AStore).
  - exact (update true ACas).
  - intros name c v K m ro a V L Hist Heap a0 b Eq B Access.
    destruct (same_call name v ltac:(discriminate) V) as (V' & A & _).
    destruct (ARead c v K m ro a V' (Lend _ _ _ L) Hist Heap b Eq B Access) as (t & Call & Rest).
    exists t. refine (conj _ Rest). change (call name v = Some t). rewrite A. exact Call.
Qed.
End Revise.

(** ## The existing promises leave the loan open

    Both theorems start from an image that reaches the call in a sound
    state. The first refuses the loan because the lender comes from
    another file. The second refuses the arguments because the
    provider defines no function at all. *)
Section Image.
Context {count : nat}.
Local Abbreviation id := (Fin.t count).
Variable raw : id -> file.
Variable locate : Z -> option (id * nat).
Variable relocate : id -> string -> option Z.
Variable V : @views count.
Variable providers : list (name * id).
Variable first : function_call.
Local Abbreviation image := (NextChoice.image raw (DirectManifest.owner providers)).
Definition tighten (accept : id -> string -> machine -> Prop) (lend : id -> function_call -> string -> machine -> Prop) :=
  Views (shared_world V) (fun i n v => valid_of V i n v /\ accept i n v)
    (fun i c n v => borrows_of V i c n v /\ lend i c n v) (rows_of V) (imports_of V) (origins_of V)
    (same_rows V) (same_origins V).
Lemma tight_honest accept lend i D rt : honest (active_world V i D) rt -> honest (active_world (tighten accept lend) i D) rt.
Proof.
  intro H. destruct rt as [symbols call stop resume].
  refine (still_honest (active_world V i D) (fun n v => valid_of V i n v /\ accept i n v)
    (fun c n v => borrows_of V i c n v /\ lend i c n v) (fun c n v L => proj1 L)
    (mkResumingLinkage symbols call stop resume) call stop (fun _ _ _ => eq_refl)
    (fun n v A => or_introl (conj (proj1 A) (conj eq_refl eq_refl))) _).
  exact H.
Qed.

(** A file's own functions keep their loans. A function that received its
    arguments in a packet lends under a shorter description of itself,
    and we count that description as belonging to the same file. *)
Definition resident k a := exists c, In (IFunc (call_function c)) (program (raw k)) /\
  (a = c \/ a = BufferedOrigin.lender c).

(** The stricter contract differs at one helper only. It may refuse the
    relocation helper a loan from a function of another file, or refuse
    that helper's arguments in a file without functions. *)
Definition compatible V' := (forall i, image V' i = image V i) /\
  DirectGrants.guarded_grants (image V') V' first locate relocate /\
  (forall i D rt, honest (active_world V i D) rt -> honest (active_world V' i D) rt) /\
  (forall k n v, n <> SelectHelper.relocator \/ ColdLoan.defines (raw k) ->
    (valid_call (at_file V' k) n v <-> valid_call (at_file V k) n v)) /\
  forall k a n v, n <> SelectHelper.relocator \/ resident k a ->
    (borrows (at_file V' k) a n v <-> borrows (at_file V k) a n v).
Variables (i j : id) (D : footprint) (c : function_call) (p q r : nat) (u v : machine).
Hypothesis Grants : DirectGrants.guarded_grants (image V) V first locate relocate.
Hypothesis Asks : ColdLoan.asks raw locate relocate V providers i c j p q u r v.
Hypothesis Sound : ColdLoan.sound V j (BufferedOrigin.lender c) v.

Theorem loan_undecided : ~ resident j (BufferedOrigin.lender c) ->
  exists V', compatible V' /\ ~ ColdJoint.batch raw locate relocate V' providers i j D c q p u.
Proof.
  intro Outside. exists (tighten (fun _ _ _ => True) (fun k a n _ => n = SelectHelper.relocator -> k = j -> resident j a)).
  split.
  - split; [reflexivity|]. split; [|split; [intros k E rt; apply tight_honest|split]].
    2: { intros k n t _. exact (conj (@proj1 _ _) (fun H => conj H I)). }
    2: { intros k a n t Same. split; [exact (@proj1 _ _)|]. intro Loan. split; [exact Loan|].
      intros Name Eq. destruct Same as [Other|Here]; [contradiction|now rewrite <- Eq]. }
    intros k a n t m w s Local Stay Names Frame Member Memory Site Lock Input.
    destruct (Grants k a n t m Local Stay Names Frame Member Memory Site Lock Input) as [Valid Loan].
    split; [exact (conj Valid I)|]. split; [exact Loan|]. intros _ ->. exists a. split; [exact Member|now left].
  - intro Batch. destruct Asks as (log & Depth & Run & Line). destruct Sound as ((m & Memory) & Site & Lock).
    destruct (Batch log r v m Depth Run Line Memory Site Lock) as [_ [_ Bad]]. exact (Outside (Bad eq_refl eq_refl)).
Qed.
Theorem input_undecided : ~ ColdLoan.defines (raw j) ->
  exists V', compatible V' /\ ~ ColdJoint.batch raw locate relocate V' providers i j D c q p u.
Proof.
  intro Data. exists (tighten (fun k n _ => n = SelectHelper.relocator -> k <> j) (fun _ _ _ _ => True)).
  split.
  - split; [reflexivity|]. split; [|split; [intros k E rt; apply tight_honest|split]].
    2: { intros k n t Same. split; [exact (@proj1 _ _)|]. intro Valid. split; [exact Valid|].
      intros Name ->. destruct Same as [Other|Here]; [contradiction|exact (Data Here)]. }
    2: { intros k a n t _. exact (conj (@proj1 _ _) (fun H => conj H I)). }
    intros k a n t m w s Local Stay Names Frame Member Memory Site Lock Input.
    destruct (Grants k a n t m Local Stay Names Frame Member Memory Site Lock Input) as [Valid Loan].
    split; [|exact (conj Loan I)]. split; [exact Valid|]. intros _ ->. exact (Data (ex_intro (fun f => In (IFunc f) (program (raw j))) _ Member)).
  - intro Batch. destruct Asks as (log & Depth & Run & Line). destruct Sound as ((m & Memory) & Site & Lock).
    destruct (Batch log r v m Depth Run Line Memory Site Lock) as [[_ Bad] _]. exact (Bad eq_refl eq_refl).
Qed.
End Image.
