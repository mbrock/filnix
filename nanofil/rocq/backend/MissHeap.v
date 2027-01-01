(** The processor changes files without changing memory. The collector
    can drop untraced objects when the provider starts, but it must
    still find the [[root]]s pinned by the suspended frames.
    No top-level theorem uses this heap proof yet. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics.
From Backend Require Import Plan Abi EmitData Layout Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  Amd64Word Amd64Memory Amd64NativeHeap Amd64AuditWorld Amd64AuditInterface SelectHeap SelectFootprint
  SelectStack SelectRebind SelectRuntime SelectRetained SelectContext SelectAdmission SelectMap SelectMapKeep Amd64Checks
  SelectCrossHeap SelectCrossStack SelectCrossMap SelectRebase SelectLocalSpace
  Regs SelectPacket SelectWire SelectImportPacket SelectFramedSafety.
From Backend Require Import SelectCrossEntry ImageViews ViewTransport PacketTransfer SelectIndirectLink.
From Backend Require SelectImport BufferEntry BufferBody BufferedOrigin SelectGenericSend.
From Backend Require Import MissScan.
Local Open Scope Z_scope.

Section Views.
Context {count:nat} (V : @views count) (D E : footprint) (i j : Fin.t count).
Let src := active_world V i D.
Let dst := active_world V j E.

(** The physical call has no incoming stack arguments. Changing files
    preserves its memory and its thread register. *)
Lemma received F c args : entered_generic F src c args -> entered (erase F) dst (physical c).
Proof.
  intro H. pose proof (BufferBody.entered_view V D i j _ _ (PacketTransfer.enter _ _ _ _ H)) as X.
  destruct X as (A & B & C & G & H1 & I1 & J & L & [Hist Lock Caches Heap Data Apart Rules Meta] & Tail).
  do 8 (split; [assumption|]). split; [|exact Tail].
  constructor; [exact Hist|exact Lock|exact Caches|exact Heap|exact Data| | |exact Meta].
  - apply apart_same. now apply (proj2 (apart_same _ D _ _ _ _ _)).
  - apply rules_same. now apply (proj2 (rules_same _ D _ _ _ _ _)).
Qed.

(** Both views give the same meaning to each pointer in the packet. *)
Lemma packet c K ro args : let s := call_machine c in let m := call_memory c in
  SelectGenericSend.packet_at c (home_lower src (live src K s m) m ro s) s 0 args (call_arguments c) ->
  SelectGenericSend.packet_at c (home_lower dst (live dst K s m) m ro s) s 0 args (call_arguments c).
Proof.
  intros s m. generalize 0 (call_arguments c). induction args as [|[a t] zs IH]; intros k [|x xs] H; try contradiction; try exact I.
  destruct H as ((d & aux & Read & Desc) & Tail). split; [|now apply IH]. exists d,aux. split; [exact Read|].
  destruct a,x; try contradiction; try exact Desc. destruct Desc as [A [[[B [C|(b & Eq & M & T)]]|R]|U]]; split; try assumption.
  - left. left. exact (conj B (or_introl C)).
  - left. left. split; [exact B|]. right. exists b. split; [exact Eq|]. split; [exact M|].
    apply traced_same. apply (proj2 (traced_same _ D _ _ _ _ _)). exact (trace V D i j _ _ _ _ _ T).
  - left. now right.
  - right. destruct U as [Fn|[Opaque|(tag & id & Cap & Eq & Held & Seen)]]; [now left|right; now left|].
    right. right. exists tag,id. split; [exact Cap|]. split; [exact Eq|]. split; [exact Held|].
    destruct (ViewTransport.mark V D i j _ _ _ _ _ _ Seen) as [Slot|[Aux|(b & obj & a & Path & Rest)]];
      [now left|right; now left|right; right; exists b,obj,a; split; [apply traced_same; now apply (proj2 (traced_same _ D _ _ _ _ _))|exact Rest]].
Qed.

Definition heap_at c F := let s := call_machine c in let m := call_memory c in
  let K := live dst (kept F) s m in let ro := readonly F in
  private_heap s K m ro (arrays_of s) s /\ caller_roots dst K s m /\ cache_state dst K m ro s /\
  shadow_rules dst s K m (arrays_of s) s /\ protected_apart dst s K m (arrays_of s) s /\
  BufferBody.registration E dst c K ro.

(** The suspended frames keep their pinned objects when the collector
    reduces the retained set to the objects it can reach. *)
Lemma collect md o how F c args thread :
  BufferedOrigin.provenance src md o how F c -> entered_generic F src c args -> valid_context src F c ->
  SelectImport.registered_generic src thread c F E -> BufferEntry.label (call_function c) = Some (call_label c) ->
  heap_at c F.
Proof.
  intros Provenance Start Valid ((Bound & OldNumbers & OldCaches & Typed & Space & Hidden & Active) & _ & _ & _ & Pins & HPins) Label.
  set (v := call_machine c). pose proof (received _ _ _ Start) as Entry.
  destruct (MissScan.scan _ _ _ _ _ _ _ Provenance Start Valid) as ([Shape Cells] & Aux & Cover).
  pose proof (conj (shape V D i j _ _ _ _ _ Shape) Cells : all_slots dst (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) as Scan.
  change (aux_rows dst (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) in Aux.
  pose proof (cross_apart _ _ _ Entry Cover) as Apart.
  pose proof (private_inside_heap _ _ _ Entry) as Private.
  pose proof (Private v eq_refl (fun _ _ => conj eq_refl eq_refl)) as Heap.
  pose proof (BufferBody.numbers_view V D i j _ _ OldNumbers : numbered_roots E dst v) as Numbers.
  pose proof Entry as (_ & _ & _ & _ & _ & _ & _ & _ & State & _).
  unfold heap_at. fold v.
  split; [intros t M P; apply narrow_heap; [exact (live_follows dst _ _ _ _ _ Heap)|now apply Private]|].
  split; [exact (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover))))))|]. split.
  - intros n g flag Cache. destruct (SelectContext.published _ _ _ _ _ _ _ State n g flag Cache) as (M & N & Hit).
    split; [exact M|]. split; [exact N|]. intros L R. destruct (Hit L R) as (X & Y & Keep & Rest).
    split; [exact X|]. split; [exact Y|]. split; [|exact Rest]. split; [exact Keep|].
    eapply SelectRuntime.registered; [exact Cache|]. unfold SelectRuntime.published,cache_pair. auto.
  - split.
    { eapply shadow_transport; [exact (cross_rules _ _ _ Entry Cover)|exact Heap|intros b [B _]; exact B|intros k id [Held _]; exact Held|reflexivity|reflexivity|reflexivity|reflexivity|auto]. }
    split; [exact (narrow_apart _ _ _ _ _ _ _ (traced dst (kept F) v (saved_origin v) (call_memory c))
      (marked dst (kept F) v (saved_origin v) (call_memory c)) Apart Heap)|].
    split.
    + intros x X. split; [intro L; exact (proj2 (Bound x X) (proj1 (BufferEntry.buffer_loan c Label x) L))|].
      intros n g flag Row. destruct (row V D j i n _ Row) as [k Found]. exact (OldCaches x X k g flag Found).
    + split; [exact Numbers|]. split.
      2: { split; [exact (scan_typed _ _ _ _ _ _ Heap (proj1 Scan) Aux Numbers Typed)|].
           split.
           2: { split; [|split; [intros b B [Keep _]; exact (Hidden b B Keep)|exact Active]].
                exact (live_pin dst _ _ _ _ _ E Heap
                  (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))) HPins). }
           intros k Pin. destruct (proj1 (Pins k) Pin) as [Word [I [obj Fnd]]].
           split; [exact Word|]. split; [split; [exact I|]|now exists obj].
           pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ I Fnd)).
           refine (proj1 (frozen_trace dst v v _ _ (kept F) (call_memory c) (saved_origin v) (private E) k
             (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))) _ _ _ _ Word) ltac:(lia)); intros; repeat split; try reflexivity; assumption. }
      intros x X. split.
      { intros (tag & id & [Held _] & InWord). apply (proj1 (Space x X)). now exists tag,id. }
      intros b obj [B _] O. unfold in_array,box_at,arrays_of.
      pose proof (proj2 (array_on _ _ _ _ _ (before _ _ _ Entry) b obj B O)) as Eq.
      cbn [physical call_machine] in Eq. rewrite Eq. exact (proj2 (Space x X) b obj B O).
Qed.
End Views.
