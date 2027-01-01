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
From Backend Require Import PacketTransfer SelectIndirectLink SelectReservation SelectVariadicDepth Amd64StaticUsesLines.
From Backend Require PacketFacts PacketRoot SelectFunctionGet SelectNamedTarget SelectGenericSend.
Import ListNotations.
Lemma depth_bound args :
  Forall (fun arg => In (SelectPacket.arg_class arg) [W;L;P]) (SelectImport.buffer_args args) ->
  promotion_depth args <= promotion_depth (SelectImport.buffer_args args).
Proof.
  intro H. assert (Same : List.length (Abi.fast_args (SelectImport.buffer_args args)) = List.length (Abi.fast_args args)).
  { clear H. induction args as [|[k x] args IH]; [easy|]. unfold SelectImport.buffer_args,Abi.fast_args in *. destruct k; cbn [map flat_map app List.length]; congruence. }
  assert (Whole : Forall (fun w => float_class (word_class w) = false) (Abi.fast_args (SelectImport.buffer_args args))).
  { generalize (SelectImport.buffer_args args) H. clear H. intros xs All. induction All as [|[k x] xs G A IH]; [constructor|].
    destruct G as [G|[G|[G|[]]]]; cbn in G; subst; cbn [Abi.fast_args flat_map app]; repeat constructor; assumption. }
  pose proof (spill_bound (map word_class (Abi.fast_args args)) (form_short_regs Registers) 0 0 4 ltac:(reflexivity) ltac:(lia)) as Bound.
  rewrite length_map in Bound. unfold promotion_depth,import_pop,import_alloc.
  rewrite (proj1 (reservation_size _ Whole)),!Zlength_correct,Same. unfold reservation,typed_locations,stack_bytes,sixteen.
  rewrite Z.add_0_l in Bound. apply Z.add_le_mono_r. apply Z.add_le_mono_r. rewrite Z.mul_comm. apply Z.mul_le_mono_nonneg_l; [lia|]. apply Z.div_le_mono; lia.
Qed.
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
(** The callee can start with the stack and arguments it received.
    We do not need to know which library routines it calls later. *)
Theorem cross_packet i j src md o F c thread D caller_rt args pl rc :
  let w := W i in let dst := W j in
  let base := call_machine o in let v := call_machine c in
  let f := call_function c in let sy := module_symbols md in
  validated src -> ready w src o -> honest w caller_rt -> static_link dst md base (limit base) ->
  (forall n g sig, local_fast md n g sig -> exists entry, fast_object dst n = Some (sig,entry)) ->
  (forall n, outside_name md n -> imported dst n = true /\ exists b, function_lower dst n = Some b) ->
  (forall n lk a items, In (IData n lk a items) md -> existsb (name_eqb n) (imported_data_names dst) = false) ->
  (forall n, value_only_import md n -> exists g flag obj, imported_data dst n = Some (g,flag) /\
    object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\ r_kind obj = GlobalData /\ r_life obj = Live) ->
  local_requirements dst md c -> In (IFunc f) md -> PacketRoot.adapter c = true -> local_objects f = [] ->
  In (fn_ret f) [RVoid;RClass Syntax.W;RClass L;RClass P] -> SelectNamedTarget.separate f = true ->
  SelectFunctionGet.function_ok md (fn_name f) = true -> function_lower dst (fn_name f) = Some (get_reg S64 RSI v) ->
  lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  limit v <= stack v - 24 + promotion_depth args ->
  promotion_depth (SelectImport.buffer_args args) + PacketRoot.drop f + 16 + Z.max 0 (SelectRep.depth rc) <= stack_slack ->
  PacketRoot.prefix_ok f (SelectImport.buffer_args args) -> outer F = base -> loan F = lent o -> stack v < stack base ->
  entered_generic F w c (SelectImport.buffer_args args) -> surviving base v -> rows w src base v (top v) -> mapped_slots w base (kept F) (call_memory c) v ->
  SelectGenericSend.packet_at c (home_lower w (live w (kept F) v (call_memory c)) (call_memory c) (readonly F) v) v 0 (SelectImport.buffer_args args) (call_arguments c) ->
  SelectImport.registered_generic w thread c F D -> PacketRoot.Generic.ready (rebind dst D) md c.
Proof.
  intros srcw w base v f sy Valid Ready Honest Static Fast Imports Local Values Locals Member Adapter NoLocal Ret Separate Ok Pin0 Plan Context Room Range Pre
    Base Loan Nested Start Links Rows Slots Sources ((Bound & OldNumbers & OldCaches & Typed & Space & Hidden & Active) & _ & _ & _ & Pins & HPins).
  destruct (ready_entered _ _ _ _ Honest Ready) as (_ & Initial & _).
  pose proof (outer_view i j _ _ _ Initial) as Outer.
  pose proof (entered_view i j _ _ (enter _ _ _ _ Start)) as Entry.
  pose proof (numbers_view i j _ _ OldNumbers) as Numbers.
  assert (Caches : forall x, private D x -> forall n g flag, data_cache w n = Some (g,flag) -> x < address g \/ address g+16 <= x).
  { intros x X n g flag E. destruct (row V old j i _ _ E) as [k Found]. exact (OldCaches x X k g flag Found). }
  assert (Args : SelectGenericSend.packet_at c (home_lower w (live w (kept F) v (call_memory c)) (call_memory c) (readonly F) v) v 0 (SelectImport.buffer_args args) (call_arguments c)).
  { generalize 0 (SelectImport.buffer_args args) (call_arguments c) Sources. clear Sources. intros k zs. revert k.
    induction zs as [|[a t] zs IH]; intros k [|x xs] H; try contradiction; try exact I.
    destruct H as ((d & aux & Read & Desc) & Tail). split; [|now apply IH]. exists d,aux. split; [exact Read|].
    destruct a,x; try contradiction; try exact Desc. destruct Desc as [A [[[B [C|(b & Eq & M & T)]]|R]|U]]; split; try assumption.
    - left. left. exact (conj B (or_introl C)).
    - left. left. split; [exact B|]. right. exists b. exact (conj Eq (conj M (trace V old i j _ _ _ _ _ T))).
    - left. now right.
    - right. destruct U as [Fn|[Opaque|(tag & id & Cap & Eq & Held & Seen)]]; [now left|right; now left|].
      right. right. exists tag,id. exact (conj Cap (conj Eq (conj Held (ViewTransport.mark V old i j _ _ _ _ _ _ Seen)))). }
  pose proof Entry as (_ & Low & _ & Back & _ & Limit & Thread & Depth & State & Free & _ & _ & _ &
    Bytes & Fit & Empty & Classes & Packet).
  cbn [erase physical outer loan call_machine call_memory kept readonly arrays] in Low,Back,Limit,Thread,Depth,State,Free,Bytes,Fit,Empty.
  assert (Below : stack (call_machine (physical c)) < stack (outer (erase F))) by exact (eq_ind_r (fun a => stack v < stack a) Nested Base).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Limit,Thread,Back,Depth. rewrite Loan in Back.
  rewrite Limit in Low. fold v in Low,Thread,Depth.
  assert (OldMeta : metadata_kept srcw base v) by (intros x X; exact (Meta x (meta V old i j x X))).
  destruct (cross_scan srcw src o v _ _ Valid Ready Back Links OldMeta ltac:(fold base; lia) Thread Rows Slots) as ([Shape Cells] & Aux & Cover).
  pose proof (conj (shape V old i j _ _ _ _ _ Shape) Cells : all_slots w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) as Scan.
  change (aux_rows w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) in Aux. clear Cells.
  fold base in Cover. rewrite <- Base in Cover. pose proof (cross_apart _ _ _ Entry Cover) as Apart.
  pose proof (private_inside_heap _ _ _ Entry) as Private.
  pose proof (Private v eq_refl (fun _ _ => conj eq_refl eq_refl)) as Heap.
  pose proof (narrow_apart _ _ _ _ _ _ _ (traced w (kept F) v (saved_origin v) (call_memory c))
    (marked w (kept F) v (saved_origin v) (call_memory c)) Apart Heap) as Small.
  pose proof Start as (_ & _ & Align & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Inline & _ & Count & _).
  assert (Reserved : forall x, PacketRoot.lent c x <-> reserved v x).
  { intro x. unfold PacketRoot.lent,PacketRoot.stack_end. rewrite Adapter. unfold reserved. fold v. rewrite Z.mul_0_r,Z.add_0_r. reflexivity. }
  constructor.
  - refine (conj Member (conj Adapter (conj NoLocal (conj Ret (conj Separate (conj Ok (conj Pin0 _))))))).
    split; [intros g k G I; rewrite Limit; exact (depths _ _ _ _ Static g k G I)|].
    destruct (limits _ _ _ Entry _ _ _ Outer Base Loan) as (SP & TLS & Floor & Sep & Map).
    change (stack (outer F) + 8 <= size_modulus S64) in SP. rewrite Base in SP.
    split; [exact Align|]. split; [fold v; lia|]. split; [now rewrite Limit|].
    exists (SelectImport.buffer_args args),pl,rc,(live w (kept F) v (call_memory c)),(readonly F).
    split; [exact Plan|]. split; [exact Context|]. split; [pose proof (depth_bound args (proj2 (proj2 Pre))); fold v; lia|].
    split; [exact Range|]. split.
    + cbn [erase outer physical call_machine] in Floor,Sep,Map. rewrite Base in Floor,Sep,Map. fold v in Map.
      change (0 <= limit v - stack_slack /\ (tls v + 24 <= limit v - stack_slack \/ stack v + 8 <= tls v) /\
        forall x, (limit v - stack_slack <= x < stack v + 8 \/ tls v <= x < tls v + 24) -> mapped v x = true).
      fold v in Limit. rewrite Limit,Thread. split; [exact Floor|]. split; [lia|]. intros x X. apply Map. lia.
    + split; [intros t M P; apply narrow_heap; [exact (live_follows w _ _ _ _ _ Heap)|now apply Private]|]. split.
      * intros x X b obj B O. destruct (Small x (protect_reserved _ _ _ _ _ _ _ X) b obj B O) as [Body [Array _]].
        exact (conj Body Array).
      * split.
        { apply import_map. split; [exact (scan_small _ _ _ _ _ _ _ Scan)|].
          pose proof (proj2 (proj1 (import_map _ _ _ _) (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))))) as [Roots Cells].
          split; [now apply roots_same|exact Cells]. }
        split; [exact (PacketFacts.cells_from_packet _ _ _ _ _ Pre Count Args)|]. split.
        { intros n g flag Cache. destruct (SelectContext.published _ _ _ _ _ _ _ State n g flag Cache) as (M & N & Hit).
          split; [exact M|]. split; [exact N|]. intros L R. destruct (Hit L R) as (X & Y & Keep & Rest).
          split; [exact X|]. split; [exact Y|]. split; [|exact Rest]. split; [exact Keep|].
          eapply SelectRuntime.registered; [exact Cache|]. unfold SelectRuntime.published,cache_pair. auto. }
        split; [exact (cross_origins _ _ _ (erase F) _ Static Outer Base Entry)|]. split.
        { apply rules_same. eapply shadow_transport; [exact (cross_rules _ _ _ Entry Cover)|exact Heap|intros b [B _]; exact B|intros k id [Held _]; exact Held|reflexivity|reflexivity|reflexivity|reflexivity|auto]. }
        split; [apply apart_same; exact Small|]. split; [intros x X; rewrite Reserved; exact (conj (proj2 (Bound x X)) (Caches x X))|].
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
        intros b obj [B _] O. unfold in_array,box_at,arrays_of.
        pose proof (proj2 (array_on _ _ _ _ _ (before _ _ _ Entry) b obj B O)) as Eq.
        cbn [physical call_machine] in Eq. rewrite Eq.
        exact (proj2 (Space x X) b obj B O).
  - exact (history _ _ _ _ _ _ _ State).
  - intros n b x Pin X L. apply (proj2 (image_space _ _ _ _ Outer x (or_intror (or_intror (or_introl (ex_intro _ n (ex_intro _ b (conj Pin X)))))))).
    change (reserved base x). rewrite <- Base. exact (subreserved _ _ _ Entry x (proj1 (Reserved x) L)).
  - exact Bytes.
  - exact (conj Fit Empty).
  - exact Free.
  - split.
    + intros n lk al items l flags Item Flag. destruct (definitions _ _ _ _ Static _ _ _ _ _ _ Item Flag) as [g G].
      exists g. split; [exact G|now apply (Local _ _ _ _ Item)].
    + intros n g ro Cache x X. pose proof (proj2 (cache_space _ _ _ _ Outer n g ro Cache x X)) as Away.
      change (~ reserved base x) in Away. rewrite <- Base in Away.
      rewrite Reserved. split; intro L; apply Away; exact (subreserved _ _ _ Entry x L).
  - exact (functions _ _ _ _ Static).
  - exact Fast.
  - exact Imports.
  - exact Values.
  - exact (private_rebased _ _ _ _ _ _ Outer (Base : outer (erase F) = base) Entry).
  - unfold v in Thread. rewrite Thread. exact (scalar_writes _ _ _ _ Outer).
  - unfold v in Thread. rewrite Thread. exact (pointer_writes _ _ _ _ Outer).
  - destruct Locals. constructor; assumption.
  - exact Inline.
  - destruct (Z_le_dec (stack v) (stack thread)) as [Le|Gt].
    { exists thread. split; [exact Le|]. intros x X. rewrite Reserved. exact (Bound x X). }
    exists v. split; [apply Z.le_refl|]. intros x X. destruct (Bound _ X) as [Bounds _]. fold v in Bounds. lia.
Qed.
End Transfer.
