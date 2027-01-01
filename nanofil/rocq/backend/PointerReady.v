(** A call into another file must leave the caller's stack intact.
    We show how the second file can start with the stack and heap
    it receives, even if the caller still holds some garbage. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Abi Layout Amd64Machine Amd64Flow Amd64File Amd64Procedure Gimso SelectRep
  Amd64Word Amd64Memory Amd64NativeHeap Amd64AuditWorld Amd64AuditInterface SelectHeap SelectFootprint
  SelectStack SelectRebind SelectRuntime SelectRetained SelectContext SelectAdmission SelectMap SelectMapKeep Amd64Checks
  SelectCrossHeap SelectCrossStack SelectCrossMap SelectRebase SelectLocalSpace
  Regs SelectPacket SelectWire SelectImportPacket.
From Backend Require SelectImport SelectMixed SelectMixedWire.
Local Open Scope Z_scope.
From Backend Require Import SelectCrossEntry ImageViews ViewTransport.
From Backend Require ImageCore OriginCore OriginScan ImageOrigin ColdOrigin PacketRoot BufferedOrigin BufferedEvent.
From Backend Require OriginStack FixedSender FixedScan FixedLimits.
Section Transfer.
Context {count : nat} (V : @views count) (old : footprint).
Local Abbreviation W i := (active_world V i old).
(** The callee sees its own file's metadata. We transfer the caller's
    roots and stack bounds to that view before checking the entry. *)
Theorem cross_ready_without_sites i j src md o how F c thread D caller_rt :
  let w := W i in let dst := W j in
  let base := call_machine o in let v := call_machine c in
  validated src -> FixedSender.ready w src o how -> honest w caller_rt -> cross_file_entry dst md o c ->
  outer F = base -> loan F = BufferedOrigin.lent o -> stack v < stack base -> wire F = args_of (call_function c) ->
  entered F w c -> surviving base v -> rows w src base v (top v) -> mapped_slots w base (kept F) (call_memory c) v ->
  argument_sources w F c -> SelectImport.registered_at w thread c F D -> ready (rebind dst D) md c.
Proof.
  intros srcw w base v Valid Ready Honest (Static & Fast & Imports & Local & Values & Locals & Member & Fixed & spec & Plan & Label & Range)
    Base Loan Nested Wire Start Links Rows Slots Sources ((Bound & OldNumbers & OldCaches & Typed & Space & Hidden & Active) & _ & _ & _ & Pins & HPins).
  pose proof (FixedSender.preservation _ _ _ _ Ready) as Preserve.
  assert (Outer : forall x, metadata w x -> mapped base x = true /\ ~ reserved base x).
  { intros x X. exact (proj2 (proj2 (entry_origins _ _ _ Preserve)) x (meta V old j i x X)). }
  pose proof (FixedLimits.limits _ _ _ _ _ _ _ Ready Honest Start Base Loan) as Bounds0.
  cbn zeta in Bounds0. fold base in Bounds0. rewrite <- Base in Bounds0.
  pose proof (ImageCore.entered_view V old i j _ _ Start) as Entry.
  pose proof (ImageCore.numbers_view V old i j _ _ OldNumbers) as Numbers.
  assert (Caches : forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g+16 <= x).
  { intros x X n g flag E. destruct (row V old j i _ _ E) as [k Found]. exact (OldCaches x X k g flag Found). }
  assert (Args : argument_sources w F c).
  { exact (ViewTransport.sources V old i j _ _ Sources). }
  pose proof Entry as (_ & Low & _ & Back & _ & Limit & Thread & Depth & State & Free & _ & _ & _ &
    Bytes & Fit & Empty & Classes & Packet).
  assert (Below : stack v < stack (outer F)) by now rewrite Base.
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Limit,Thread,Back,Depth. rewrite Loan in Back.
  rewrite Limit in Low. fold v in Low,Thread,Depth.
  assert (OldMeta : metadata_kept srcw base v) by (intros x X; exact (Meta x (meta V old i j x X))).
  destruct (FixedScan.cross_scan srcw src o how v _ _ Valid Ready Back Links OldMeta ltac:(fold base; lia) Thread Rows Slots) as ([Shape Cells] & Aux & Cover).
  pose proof (conj (shape V old i j _ _ _ _ _ Shape) Cells : all_slots w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) as Scan.
  change (aux_rows w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) in Aux. clear Cells.
  fold base in Cover. rewrite <- Base in Cover. pose proof (cross_apart _ _ _ Entry Cover) as Apart.
  pose proof (private_inside_heap _ _ _ Entry) as Private.
  pose proof (Private v eq_refl (fun _ _ => conj eq_refl eq_refl)) as Heap.
  pose proof (narrow_apart _ _ _ _ _ _ _ (traced w (kept F) v (saved_origin v) (call_memory c))
    (marked w (kept F) v (saved_origin v) (call_memory c)) Apart Heap) as Small.
  pose proof (FixedSender.cases _ _ _ _ Ready) as Either.
  assert (Inline : inline_space o).
  { destruct Either as [[R _]|R]; [|exact (proj1 (proj2 (FixedSender.bounds _ _ _ _ R)))].
    apply ColdOrigin.source_entry in R as [R|R]; [exact (initial_cc _ _ _ R)|exact (PacketRoot.Generic.initial_cc _ _ _ R)]. }
  constructor.
  - split.
    + split; [exact Member|]. exists spec, (Amd64AuditWorld.World v (call_memory c) (readonly F) (fun _ => CNone)).
      refine (conj Plan (conj Label (conj eq_refl (conj eq_refl (conj _ Fixed))))).
      destruct (OriginStack.cross_entry _ _ _ Entry Below Bounds0 _ Range) as [Check Map].
      split; [exact Check|]. split; [|rewrite <- Limit in Low; exact (conj Low Map)].
      exists (live w (kept F) v (call_memory c)). split; [intros t M P; apply narrow_heap; [exact (live_follows w _ _ _ _ _ Heap)|now apply Private]|]. split.
      * intros x X b obj B O. destruct (Small x (protect_reserved _ _ _ _ _ _ _ X) b obj B O) as [Body [Array _]].
        exact (conj Body Array).
      * split; [exact (OriginStack.cross_inputs _ _ _ Entry Below _ Base Bounds0 _ Inline (fun _ H => proj1 H))|].
        split.
        { apply import_map. split; [exact (scan_small _ _ _ _ _ _ _ Scan)|].
          pose proof (proj2 (proj1 (import_map _ _ _ _) (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))))) as [Roots Cells].
          split; [now apply roots_same|exact Cells]. }
        split; [exact (live_packet _ _ _ Wire Packet Args)|]. split.
        { intros n g flag Cache. destruct (SelectContext.published _ _ _ _ _ _ _ State n g flag Cache) as (M & N & Hit).
          split; [exact M|]. split; [exact N|]. intros L R. destruct (Hit L R) as (X & Y & Keep & Rest).
          split; [exact X|]. split; [exact Y|]. split; [|exact Rest]. split; [exact Keep|].
          eapply SelectRuntime.registered; [exact Cache|]. unfold SelectRuntime.published,cache_pair. auto. }
        split; [exact (OriginCore.cross_origins _ _ _ _ _ Static Outer Base Entry)|]. split.
        { apply rules_same. eapply shadow_transport; [exact (cross_rules _ _ _ Entry Cover)|exact Heap|intros b [B _]; exact B|intros k id [Held _]; exact Held|reflexivity|reflexivity|reflexivity|reflexivity|auto]. }
        split; [apply apart_same; exact Small|]. split; [intros x X; exact (conj (proj2 (Bound x X)) (Caches x X))|].
        split; [exact Numbers|]. split.
        2: { split; [exact (scan_typed _ _ _ _ _ _ Heap (proj1 Scan) Aux Numbers Typed)|].
             split.
             2: { split; [|split; [intros b B [Keep _]; exact (Hidden b B Keep)|exact Active]].
                  exact (live_pin w _ _ _ _ _ D Heap
                    (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))) HPins). }
             intros k Pin. destruct (proj1 (Pins k) Pin) as [Word [I [obj Fnd]]].
             split; [exact Word|]. split; [split; [exact I|]|now exists obj].
             pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ I Fnd)).
             refine (proj1 (frozen_trace w v v _ _ (kept F) (call_memory c) (saved_origin v) (private D) k
               (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))) _ _ _ _ Word) ltac:(lia)); intros; repeat split; try reflexivity; assumption. }
        intros x X. split.
        { intros (tag & id & [Held _] & InWord). apply (proj1 (Space x X)). now exists tag,id. }
        intros b obj [B _] O. unfold in_array,box_at,arrays_of. rewrite (proj2 (array_on _ _ _ _ _ (before _ _ _ Entry) b obj B O)).
        exact (proj2 (Space x X) b obj B O).
    + split; [exact Classes|]. intros g k G I. rewrite Limit. exact (depths _ _ _ _ Static g k G I).
  - exact (history _ _ _ _ _ _ _ State).
  - intros n b x Pin X L. apply (proj2 (Outer x (or_intror (or_intror (or_introl (ex_intro _ n (ex_intro _ b (conj Pin X)))))))).
    change (reserved base x). rewrite <- Base. exact (subloan _ _ _ Entry Below x L).
  - exact Bytes.
  - exact (conj Fit Empty).
  - exact Free.
  - split.
    + intros n lk al items l flags Item Flag. destruct (definitions _ _ _ _ Static _ _ _ _ _ _ Item Flag) as [g G].
      exists g. split; [exact G|now apply (Local _ _ _ _ Item)].
    + intros n g ro Cache x X. destruct (row V old j i _ _ Cache) as [k Found].
      assert (Away : ~ reserved base x).
      { exact (entry_cache _ _ _ Preserve k g ro Found x X). }
      change (~ reserved base x) in Away. rewrite <- Base in Away.
      split; intro L; apply Away; [exact (subloan _ _ _ Entry Below x L)|exact (subreserved _ _ _ Entry x L)].
  - exact (functions _ _ _ _ Static).
  - exact Fast.
  - exact Imports.
  - exact Values.
  - intros h t mem Hist Change. pose proof (private_inside _ _ _ _ _ Entry Change) as Inside.
    rewrite Base in Inside. unfold v in Thread. rewrite Thread.
    exact (entry_stable _ _ _ Preserve h t mem Hist Inside).
  - unfold v in Thread. rewrite Thread. destruct Either as [[R _]|[[R _] _]]; [|exact (BufferedOrigin.scalar _ _ _ R)].
    apply ColdOrigin.source_entry in R as [R|R]; [exact (payload_stable _ _ _ R)|exact (PacketRoot.Generic.payload_stable _ _ _ R)].
  - unfold v in Thread. rewrite Thread. destruct Either as [[R _]|[[R _] _]]; [|exact (BufferedOrigin.pointer _ _ _ R)].
    apply ColdOrigin.source_entry in R as [R|R]; [exact (pointer_stable _ _ _ R)|exact (PacketRoot.Generic.pointer_stable _ _ _ R)].
  - destruct Locals. constructor; assumption.
  - destruct Inline as [Size Buffer]. unfold inline_space,cc. cbn zeta. fold v. rewrite Thread.
    split; [exact Size|]. intros x X. destruct (Buffer x X) as [Read ApartStack].
    split; [rewrite Back; [exact Read|unfold BufferedOrigin.lent; destruct (BufferedOrigin.buffered o); right; now right]|].
    unfold v. rewrite Limit. fold v. unfold base in *. lia.
  - destruct (Z_le_dec (stack v) (stack thread)) as [Le|Gt]; [now exists thread|].
    exists v. split; [apply Z.le_refl|]. intros x X. destruct (Bound _ X) as [Bounds _]. fold v in Bounds. lia.
Qed.
End Transfer.
