(** A loader may register a function [[lower]] without giving the
    program a name for it. The collector needs both words of the
    header. It never needs the entry addresses or the signature. *)
From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Published SelectFootprint SelectRuntime
  SelectRep ImageViews HeapCheck.
From Backend Require ImageEnvironment ImageRegistry EntryHeap EntrySpace EntryShadow.
Import ListNotations.
Local Open Scope Z_scope.

Definition agrees T w := forall b, outside_function w b <-> In b (ImageEnvironment.opaque_rows T).

Lemma canonical T i w : agrees T (ImageEnvironment.view_of T i w).
Proof. intro b. reflexivity. Qed.

Lemma active {count} T (V : @views count) i D : agrees T (shared_world V) ->
  agrees T (active_world V i D).
Proof. intro A. exact A. Qed.

Lemma distinct T w : agrees T w -> function_lower w = ImageEnvironment.lower T ->
  ImageEnvironment.coherent T = true ->
  forall b, outside_function w b -> forall n, function_lower w n <> Some b.
Proof.
  intros A L Good b Pin n Named. rewrite L in Named.
  exact (ImageRegistry.disjoint T n b Good Named (proj1 (A b) Pin)).
Qed.

(** Each header must lie outside the adapter's scratch space and
    every retained object, shadow array and handle. A header can end
    exactly where another allocation starts. *)
Definition bounds (ks : keys) m v :=
  let tests := map (fun i => match object_region i (m_regions m) with
    | None => fun _ : Z => false
    | Some obj => let a := arr v i in let p := addr i-16 in let q := Z.max (addr i) (r_end obj) in
      let end_array := a+(r_end obj-addr i) in
      fun b => apart (b-16) b p q && ((a =? 0) || apart (b-16) b a end_array) end) (fst ks) in
  let lo := limit v-stack_slack in let hi := stack v+8 in let thread := tls v in
  fun b => HeapCheck.header v b && apart (b-16) b lo hi &&
    apart (b-16) b thread (thread+24) && apart (b-16) b (thread+128) (thread+640) &&
    forallb (fun test => test b) tests &&
    forallb (fun '(_,i) => apart (b-16) b (addr i-16) (addr i)) (snd ks).

Definition protected ks m v b := function_header v b /\ forall x, b-16 <= x < b ->
  mapped v x = true /\ ~ reserved v x /\ ~ EntryHeap.owns (keep ks) m (arr v) x.

Lemma bounds_sound ks m v b : bounds ks m v b = true -> protected ks m v b.
Proof.
  unfold bounds. rewrite !andb_true_iff,HeapCheck.header_ok,forallb_forall.
  intros [[[[[Header Stack] TLS] Inline] Objects] Handles].
  assert (Clear : EntrySpace.clear_range ks m v (b-16) b = true).
  { unfold EntrySpace.clear_range. rewrite andb_true_iff,forallb_forall. split; [|exact Handles].
    intros i I. specialize (Objects _ (in_map _ _ _ I)). unfold region_test.
    cbn beta in Objects. destruct (object_region i (m_regions m)); exact Objects. }
  split; [exact Header|]. intros x X. split.
  - destruct Header as (_ & _ & A & _ & B & _). unfold accessible in A,B.
    rewrite all_mapped_spec in A,B. cbn [size_bytes] in A,B.
    destruct (Z_lt_ge_dec x (b-8)).
    + replace x with (b-16+(x-(b-16))) by lia. apply A. cbn. lia.
    + replace x with (b-8+(x-(b-8))) by lia. apply B. cbn. lia.
  - split; [|intro Own; exact (EntrySpace.outside _ _ _ _ _ Clear x Own X)].
    apply separated in Stack,TLS,Inline. unfold reserved,cc,cc_at. lia.
Qed.

Definition member rows b := existsb (Z.eqb b) rows.

Lemma registered T w b : agrees T w ->
  (member (ImageEnvironment.opaque_rows T) b = true <-> outside_function w b).
Proof.
  intro A. rewrite (A b). unfold member. rewrite existsb_exists. split.
  - intros (d & I & E). apply Z.eqb_eq in E. now subst d.
  - intro I. exists b. split; [exact I|apply Z.eqb_refl].
Qed.

Theorem registry T w ks m v : agrees T w ->
  forallb (bounds ks m v) (ImageEnvironment.opaque_rows T) = true ->
  forall b, outside_function w b -> protected ks m v b.
Proof.
  intros A All b Pin. apply bounds_sound. rewrite forallb_forall in All.
  exact (All b (proj1 (A b) Pin)).
Qed.

(** Check the actual retained slots, rather than a list of candidate
    functions supplied by the loader. Removing a registration cannot
    remove the corresponding edge from this scan. *)
Definition edges rows (ks : keys) m v := forallb (fun i => region_test m i (fun obj =>
  (arr v i =? 0) || every (addr i) (r_end obj) (fun a =>
    if (a mod 8 =? 0) && (a+8 <=? r_end obj) then
      match aux_at m a with OpaqueFn b => member rows b | _ => true end
    else true))) (fst ks).

Definition check rows ks m v := edges rows ks m v && forallb (bounds ks m v) rows.

Lemma edge rows ks m v lw b : edges rows ks m v = true ->
  shadow_ref (keep ks) m (arr v) v lw (OpaqueFn b) -> member rows b = true.
Proof.
  intros All (i & obj & a & I & O & (L & H & Align) & NZ & _ & Cap).
  unfold edges in All. rewrite forallb_forall in All. specialize (All i I).
  unfold region_test in All. rewrite O,(proj2 (Z.eqb_neq _ _) NZ) in All.
  apply orb_true_iff in All as [Bad|All]; [discriminate|].
  pose proof (at_byte _ _ _ All a ltac:(lia)) as Slot. cbn beta in Slot.
  rewrite Align,Z.eqb_refl,(proj2 (Z.leb_le _ _) H),Cap in Slot. exact Slot.
Qed.

Lemma empty ks m v : check [] ks m v = true ->
  forall lw b, ~ shadow_ref (keep ks) m (arr v) v lw (OpaqueFn b).
Proof.
  unfold check. rewrite andb_true_iff. intros [All _] lw b Ref.
  pose proof (edge _ _ _ _ _ _ All Ref). discriminate.
Qed.

Lemma away rows ks m v : check rows ks m v = true ->
  forall b, shadow_ref (keep ks) m (arr v) v b (OpaqueFn b) ->
    forall x, b-16 <= x < b -> ~ reserved v x.
Proof.
  unfold check. rewrite andb_true_iff,forallb_forall. intros [Edges All] b Ref x X.
  pose proof (edge _ _ _ _ _ _ Edges Ref) as M. apply existsb_exists in M as (d & I & E).
  apply Z.eqb_eq in E. subst d. exact (proj1 (proj2 (proj2 (bounds_sound _ _ _ _ (All b I)) x X))).
Qed.

(** The heap fixes the lower in the physical shadow. Registration
    ties that value to the shared world, even when the raw pointer
    has moved away from the start of the function. *)
Theorem sound T w ks m v : agrees T w -> heap_ok ks m v = true ->
  check (ImageEnvironment.opaque_rows T) ks m v = true ->
  (forall b, outside_function w b -> protected ks m v b) /\
  forall lw b, shadow_ref (keep ks) m (arr v) v lw (OpaqueFn b) ->
    lw = b /\ outside_function w b /\ function_header v b.
Proof.
  unfold check. rewrite andb_true_iff. intros A Ok [Edges Bounds].
  pose proof (registry _ _ _ _ _ A Bounds) as All. split; [exact All|].
  intros lw b Ref. pose proof (proj1 (registered _ _ b A) (edge _ _ _ _ _ _ Edges Ref)) as Pin.
  split; [|exact (conj Pin (proj1 (All b Pin)))].
  destruct Ref as (i & obj & a & I & O & Pos & NZ & Read & Cap).
  pose proof (shadows_on _ _ _ _ _ (heap_sound _ _ _ Ok) i obj I O a Pos) as Slot.
  unfold shadow_on in Slot. rewrite (proj2 (Z.eqb_neq _ _) NZ) in Slot.
  destruct Slot as (_ & _ & _ & _ & _ & Root). rewrite Read,Cap in Root.
  destruct Root as [[[Native _]|(d & r & _ & _ & _ & E & _)]|[(n & E & _)|[(p & E & L & _)|(k & j & E & _)]]];
    try discriminate.
  - inversion Native as [|d]; subst. destruct (ro v d); discriminate.
  - destruct (ro v d); discriminate.
  - congruence.
Qed.

(** A private stack write can change the adapter's own bytes. The
    checked interval excludes those bytes, so the same function header
    still describes a pointer after the write. *)
Theorem durable T w ks m v : agrees T w -> EntryHeap.fresh m -> heap_ok ks m v = true ->
  EntrySpace.stack_clear ks m v = true -> check (ImageEnvironment.opaque_rows T) ks m v = true ->
  private_heap v (keep ks) m (ro v) (arr v) v.
Proof.
  intros A Fresh Ok Stack Test.
  apply (EntryHeap.durable _ _ _ _ _ (heap_sound _ _ _ Ok) Fresh (EntrySpace.reserve _ _ _ Stack)).
  intros b Ref t Map Change.
  destruct (proj2 (sound _ _ _ _ _ A Ok Test) b b Ref) as (_ & _ & Header).
  assert (Same : forall p, p = b-16 \/ p = b-8 -> read_at S64 (bytes t) p = read_at S64 (bytes v) p).
  { intros p P. apply read_at_agree. intros i I. cbn in I. apply Change.
    pose proof (away _ _ _ _ Test b Ref (p+i) ltac:(lia)) as Gap.
    unfold reserved,cc,cc_at in *. lia. }
  unfold function_header,accessible. rewrite Map,!Same by auto. exact Header.
Qed.

(** The loader supplies the function registry. The caller still has to
    authorize the handles and separate the heap from protected storage. *)
Theorem shadows T w ks m v : agrees T w -> EntryHeap.fresh m -> heap_ok ks m v = true ->
  check (ImageEnvironment.opaque_rows T) ks m v = true ->
  (forall x, EntryHeap.owns (keep ks) m (arr v) x ->
    ~ protected_word w v (plain (fun _ => False)) m (arr v) v x) ->
  authorized w (keep ks) -> shadow_rules w v (keep ks) m (arr v) v /\
    protected_apart w v (keep ks) m (arr v) v.
Proof.
  intros A Fresh Ok Test Clear Auth.
  assert (Pin : forall lw b, shadow_ref (keep ks) m (arr v) v lw (OpaqueFn b) ->
    lw = b /\ outside_function w b).
  { intros lw b Ref. destruct (proj2 (sound _ _ _ _ _ A Ok Test) lw b Ref) as [E [P _]]. auto. }
  pose proof (heap_sound _ _ _ Ok) as H. split.
  - exact (EntryShadow.rules _ _ _ _ _ H Fresh Clear Pin Auth).
  - exact (EntryShadow.protected _ _ _ _ _ H Fresh Clear Pin).
Qed.
