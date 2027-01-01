(** A call into another file must leave the caller's stack intact.
    We show how the second file can start with the stack and heap
    it receives, even if the caller still holds some garbage. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Abi EmitData Layout Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  Amd64Word Amd64Memory Amd64NativeHeap Amd64AuditWorld Amd64AuditInterface SelectHeap SelectFootprint
  SelectStack SelectRebind SelectRuntime SelectRetained SelectContext SelectAdmission SelectMap SelectMapKeep Amd64Checks
  SelectCrossHeap SelectCrossStack SelectCrossMap SelectRebase SelectLocalSpace
  Regs SelectPacket SelectWire SelectImportPacket.
From Backend Require Import SelectCrossEntry ImageViews ViewTransport PacketTransfer SelectIndirectLink.
From Backend Require SelectImport BufferEntry.
Import ListNotations.
Local Open Scope Z_scope.

(** The [[root]]s and data caches must stay outside the adapter's loan.
    All the bounds refer to the actual entry, including its label. *)
Definition tables w md c :=
  (forall n lk align items linkage flags, In (IData n lk align items) md ->
    linkage_flags lk = Some (linkage,flags) -> exists g, data_cache w n = Some (g,has_readonly flags) /\
      existsb (name_eqb n) (imported_data_names w) = false) /\
  forall n g ro, data_cache w n = Some (g,ro) ->
    forall x, address g <= x < address g + 16 -> ~ BufferEntry.loan c x /\ ~ reserved (call_machine c) x.
Definition registration D w c K ro := let s := call_machine c in let m := call_memory c in
  (forall x, private D x -> ~ BufferEntry.loan c x /\
    forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g+16 <= x) /\
  numbered_roots D w s /\ separated D K m (arrays_of s) s /\ typed D w K m ro s /\
  (forall i, SelectRuntime.pins D i -> frozen (private D) s (addr i) /\ SelectRuntime.present K m i) /\
  (forall k i, handle_pins D k i -> frozen (private D) s (addr i) /\ handles K k i) /\
  (forall b, hidden D b -> ~ K b) /\
  forall b, hidden D b -> exists e,
    object_region b (m_regions m) = Some (mkRegion b e Stack Live).
Record body w md c : Prop := {
  memory_at_entry : represents_memory w (call_machine c) (call_memory c);
  memory_ok : LocatedMemory.canonical_memory (call_memory c);
  regions : objects_fit (m_regions (call_memory c)) /\ freed_empty (m_regions (call_memory c));
  lock : lock_state w (bytes (call_machine c)) (tls (call_machine c)) = released;
  objects : forall n b x, function_lower w n = Some b -> function_bytes w n b x -> ~ BufferEntry.loan c x;
  caches : tables w md c;
  origins : origin_tables w md (call_machine c);
  roots : exists K ro, registration (registered_frame w) w c K ro;
  local : local_requirements w md c;
  arrays_at_entry : inline_space c;
  pages : forall x, limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 ->
    mapped (call_machine c) x = true
}.
Section Transfer.
Context {count : nat} (V : @views count) (old : footprint).
Local Abbreviation W i := (active_world V i old).
Lemma outer_view i j o s l : outermost (W i) o s l -> outermost (W j) o s l.
Proof.
  intros [Floor Agree Space Header Cache Reserve Private Scalar Pointer].
  constructor; [exact Floor| | |exact Header| |exact Reserve|exact Private|exact Scalar|exact Pointer].
  - intros x X. exact (Agree x (meta V old j i x X)).
  - intros x X. exact (Space x (meta V old j i x X)).
  - intros n g flag E. destruct (row V old j i _ _ E) as [k Found]. exact (Cache k g flag Found).
Qed.
Lemma entered_view i j F c : entered F (W i) c -> entered F (W j) c.
Proof.
  intros (A & B & C & E & G & H & L & M & State & Tail).
  do 8 (split; [assumption|]). split; [exact (keep V old i j _ _ _ _ _ _ State)|exact Tail].
Qed.
Lemma numbers_view i j D s : numbered_roots D (W i) s -> numbered_roots D (W j) s.
Proof.
  intros N p cap R. destruct (N p cap R) as [A [B C]]. split; [exact A|]. split; [exact B|].
  intros Nonzero. destruct (C Nonzero) as [(a & o & k & Link & L & Rest)|(a & o & k & n & Link & L & Rest)].
  - left. exists a,o,k. exact (conj Link (conj (origin V old i j _ _ L) Rest)).
  - right. exists a,o,k,n. exact (conj Link (conj (origin V old i j _ _ L) Rest)).
Qed.

(** The caller has already put every argument in the thread buffer.
    A callee with many fixed parameters still borrows no stack arguments.
    The collector can use the same saved [[root]]s at either entry. *)
Theorem crossing i j src md o F c thread D caller_rt args :
  let srcw := W i in let w := W j in let base := call_machine o in let v := call_machine c in
  ready srcw src o -> honest srcw caller_rt -> static_link w md base (limit base) ->
  (forall n lk a items, In (IData n lk a items) md -> existsb (name_eqb n) (imported_data_names w) = false) ->
  local_requirements w md c -> outer F = base -> SelectContext.loan F = lent o ->
  entered_generic F srcw c args -> SelectImport.registered_generic srcw thread c F D ->
  BufferEntry.label (call_function c) = Some (call_label c) -> body (rebind w D) md c.
Proof.
  intros srcw w base v Ready Honest Static Local Locals Base Loan Start
    ((Bound & OldNumbers & OldCaches & Typed & Space & Hidden & Active) & _ & _ & _ & Pins & HPins) Label.
  destruct (ready_entered _ _ _ _ Honest Ready) as (_ & Initial & _).
  pose proof (outer_view i j _ _ _ Initial) as Outer.
  pose proof (entered_view i j _ _ (enter _ _ _ _ Start)) as Entry.
  pose proof Entry as (_ & _ & _ & _ & _ & Limit & _ & Depth & State & Free & _ & _ & _ & Bytes & Fit & Empty & _).
  pose proof (BufferEntry.buffer_loan c Label) as Reserved.
  constructor.
  - exact (history _ _ _ _ _ _ _ State).
  - exact Bytes.
  - exact (conj Fit Empty).
  - exact Free.
  - intros n b x Pin X L. apply (proj2 (image_space _ _ _ _ Outer x (or_intror (or_intror (or_introl (ex_intro _ n (ex_intro _ b (conj Pin X)))))))).
    change (reserved base x). rewrite <- Base. exact (subreserved _ _ _ Entry x (proj1 (Reserved x) L)).
  - split.
    + intros n lk al items l flags Item Flag. destruct (definitions _ _ _ _ Static _ _ _ _ _ _ Item Flag) as [g G].
      exists g. split; [exact G|now apply (Local _ _ _ _ Item)].
    + intros n g ro Cache x X. pose proof (proj2 (cache_space _ _ _ _ Outer n g ro Cache x X)) as Away.
      change (~ reserved base x) in Away. rewrite <- Base in Away.
      split; intro L; apply Away; apply (subreserved _ _ _ Entry x); [now apply Reserved|exact L].
  - exact (cross_origins _ _ _ (erase F) _ Static Outer Base Entry).
  - exists (kept F),(readonly F). split.
    + intros x X. split; [intro L; exact (proj2 (Bound x X) (proj1 (Reserved x) L))|].
      intros n g flag E. destruct (row V old j i _ _ E) as [k Found]. exact (OldCaches x X k g flag Found).
    + split; [exact (numbers_view i j _ _ OldNumbers)|]. split.
      * intros x X. split; [exact (proj1 (Space x X))|].
        intros b obj B O. unfold in_array,box_at,arrays_of.
        pose proof (proj2 (array_on _ _ _ _ _ (before _ _ _ Entry) b obj B O)) as Eq.
        cbn [physical call_machine] in Eq |- *.
        rewrite Eq. exact (proj2 (Space x X) b obj B O).
      * split; [exact Typed|]. split; [intros k Pin; exact (proj1 (Pins k) Pin)|].
        split; [intros k id Pin; exact (proj1 (HPins k id) Pin)|now split].
  - destruct Locals. constructor; assumption.
  - destruct Start as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Inline & _). exact Inline.
  - destruct (limits _ _ _ Entry _ _ _ Outer Base Loan) as (_ & _ & _ & _ & Map).
    change (limit v = limit (outer F)) in Limit. change (stack v <= stack (outer F)) in Depth.
    intros x X. apply Map. left.
    change (limit (outer F) - stack_slack <= x < stack (outer F) + 8). fold v in X. lia.
Qed.
End Transfer.
