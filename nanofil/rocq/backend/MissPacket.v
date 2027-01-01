(** A variadic function may send another packet while its own caller
    waits. We trace the [[root]]s through both calls without assuming
    that the first packet arrived through a fixed entry. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics ExternalMachine.
From Backend Require FixedActivation FixedSender FixedScan FixedLimits BufferedAccess BufferedChildScan BufferedChildFixed.
From Backend Require BufferBody BufferEntry BufferedOrigin LocatedTyped.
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
From Backend Require PacketCore OriginLimits OriginScan ImageOrigin ColdOrigin.
Lemma cross_origins w md o F c : let s := call_machine o in
  static_link w md s (limit s) -> (forall x, metadata w x -> mapped s x = true /\ ~ reserved s x) -> outer F = s ->
  entered F w c -> origin_tables w md (call_machine c).
Proof.
  intros s Static Outer Base Entry. pose proof Entry as (_ & _ & _ & _ & _ & _ & _ & _ & State & _).
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Same. rewrite Base in Same.
  split.
  - intros f Member which Kind.
    destruct (records _ _ _ _ Static f Member which Kind) as (p & info & Found & Counts).
    exists p,info. split; [exact Found|]. intros pl Plan. specialize (Counts pl Plan).
    assert (Listed : listed w p info) by (eexists; exact Found).
    pose proof (proj2 (listed_records _ _ _ _ Static p info Listed)) as Read.
    rewrite <- Read in Listed,Counts |- *. destruct (counts_kept _ _ _ _ Same Listed) as (_ & _ & Keep).
    unfold origin_counts. rewrite (proj1 (Keep 16 ltac:(auto))),(proj1 (Keep 36 ltac:(auto))),(proj1 (Keep 40 ltac:(auto))). exact Counts.
  - split.
    + intros p info L. destruct (listed_records _ _ _ _ Static p info L) as [NZ Read].
      split; [exact NZ|]. rewrite <- Read at 1. unfold word_at. apply read_at_agree. intros i I.
      change (0 <= i < 8) in I. apply Same. right. left. exists p,info. split; [exact L|lia].
    + intros x X. destruct (Outer x X) as [Map Away]. split.
      * now rewrite (proj2 (Same x X)).
      * intro Y. apply Away. change (reserved s x). rewrite <- Base. exact (subreserved _ _ _ Entry x Y).
Qed.
Section Transfer.
Context {count : nat} (V : @views count) (old : footprint).
Local Abbreviation W i := (active_world V i old).
(** The callee can start with the stack and arguments it received.
    We do not need to know which library routines it calls later.
    The sender can itself be a variadic function that received a converted
    packet. Its public entry still maps the stack that it lends. *)
Theorem cross_packet i j src md o how F c thread D caller_rt site ys words fr :
  let w := W i in let dst := W j in
  let base := call_machine o in let v := call_machine c in
  let f := call_function c in let args := site_args site in let child := BufferedOrigin.with_arguments c ys in
  validated src -> (FixedSender.ready w src o how \/ BufferedAccess.ready w src o) -> honest w caller_rt -> static_link dst md base (limit base) ->
  (forall n lk a items, In (IData n lk a items) md -> existsb (name_eqb n) (imported_data_names dst) = false) ->
  local_requirements dst md child -> In (IFunc f) md -> variadic_func f = false -> BufferEntry.label f = Some (call_label c) ->
  BufferEntry.check f site = true -> (List.length (fn_params f) <= List.length args)%nat ->
  indirect_call_conv f (site_result site) args (call_arguments c) = Some (Converted ys words) ->
  packet_frame f (ys,call_arguments c) = Some fr -> LocatedTyped.pointer_arguments (call_arguments c) ->
  LocatedTyped.canonical_args f ys -> outer F = base -> loan F = BufferedOrigin.lent o -> stack v < stack base ->
  entered_generic F w c (SelectImport.buffer_args args) -> surviving base v -> rows w src base v (top v) -> mapped_slots w base (kept F) (call_memory c) v ->
  SelectGenericSend.packet_at c (home_lower w (live w (kept F) v (call_memory c)) (call_memory c) (readonly F) v) v 0 (SelectImport.buffer_args args) (call_arguments c) ->
  SelectImport.registered_generic w thread c F D -> BufferedOrigin.packet_entry (rebind dst D) md child site (call_arguments c).
Proof.
  intros srcw w base v f args child Valid Ready Honest Static Local Locals Member FixedArity Label Check Enough Convert Frame Pointers Canon
    Base Loan Nested Start Links Rows Slots Sources ((Bound & OldNumbers & OldCaches & Typed & Space & Hidden & Active) & _ & _ & _ & Pins & HPins).
  assert (Pres : preservation srcw src o)
    by (destruct Ready as [R|R]; [exact (FixedSender.preservation _ _ _ _ R)|exact (BufferedAccess.preserve _ _ _ R)]).
  assert (Outer : forall x, metadata w x -> mapped base x = true /\ ~ reserved base x).
  { intros x X. exact (proj2 (proj2 (entry_origins _ _ _ Pres)) x (meta V old j i x X)). }
  pose proof (PacketCore.entered_view V old i j _ _ (enter _ _ _ _ Start)) as Entry.
  pose proof (PacketCore.numbers_view V old i j _ _ OldNumbers) as Numbers.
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
  assert (Scanned : all_slots srcw (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v) /\
    aux_rows srcw (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v) /\
    (forall x, outer_word v x -> reserved base x \/ outer_word base x)).
  { assert (Within : limit base - stack_slack <= stack v <= stack base) by (fold base; lia).
    destruct Ready as [R|R].
    - exact (FixedScan.cross_scan srcw src o how v _ _ Valid R Back Links OldMeta Within Thread Rows Slots).
    - exact (BufferedChildScan.cross_scan srcw src o v _ _ Valid R Back Links OldMeta Within Thread Rows Slots). }
  destruct Scanned as ([Shape Cells] & Aux & Cover).
  pose proof (conj (shape V old i j _ _ _ _ _ Shape) Cells : all_slots w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) as Scan.
  change (aux_rows w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v)) in Aux. clear Cells.
  fold base in Cover. rewrite <- Base in Cover. pose proof (cross_apart _ _ _ Entry Cover) as Apart.
  pose proof (private_inside_heap _ _ _ Entry) as Private.
  pose proof (Private v eq_refl (fun _ _ => conj eq_refl eq_refl)) as Heap.
  pose proof (narrow_apart _ _ _ _ _ _ _ (traced w (kept F) v (saved_origin v) (call_memory c))
    (marked w (kept F) v (saved_origin v) (call_memory c)) Apart Heap) as Small.
  pose proof Start as (_ & _ & Align & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Inline & _ & Count & _).
  pose proof (BufferEntry.buffer_loan child Label) as Reserved.
  assert (Lends : stack base + 8 <= size_modulus S64 /\ tls base + 24 <= size_modulus S64 /\ 0 <= limit base - stack_slack /\
    (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) /\
    forall x, limit base - stack_slack <= x < stack base + 8 \/ tls base <= x < tls base + 24 -> mapped v x = true).
  { destruct Ready as [R|R].
    - exact (FixedLimits.limits _ _ _ _ _ _ _ R Honest (enter _ _ _ _ Start) Base Loan).
    - pose proof (BufferedChildFixed.limits _ _ _ _ _ _ R Honest (enter _ _ _ _ Start) Base Loan) as H.
      change (outer (erase F)) with (outer F) in H. rewrite Base in H. exact H. }
  destruct Lends as (SP & TLS & Floor & Sep & Map).
  pose proof (cross_origins _ _ _ (erase F) _ Static Outer Base Entry) as Origins.
  split; [exact Member|]. split; [exact FixedArity|]. split; [exact Label|].
  assert (Stable : forall h t mem, represents_memory (rebind w D) h mem -> private_change v h t ->
    represents_memory (rebind w D) t mem /\ lock_state (rebind w D) (bytes t) (tls v) = lock_state (rebind w D) (bytes h) (tls v)).
  { intros h t mem Hist Change. pose proof (private_inside _ _ _ _ _ Entry Change) as Inside.
    cbn [erase outer] in Inside. rewrite Base in Inside. rewrite Thread.
    exact (entry_stable _ _ _ Pres h t mem Hist Inside). }
  assert (Roots : caller_roots (rebind w D) (live w (kept F) v (call_memory c)) v (call_memory c)).
  { apply import_map. split; [exact (scan_small _ _ _ _ _ _ _ Scan)|].
    pose proof (proj2 (proj1 (import_map _ _ _ _) (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (proj2 (cross_rules _ _ _ Entry Cover)))))))) as [Roots Cells].
    split; [now apply roots_same|exact Cells]. }
  assert (Reg : BufferBody.registration D (rebind w D) child (live w (kept F) v (call_memory c)) (readonly F)).
  { split; [intros x X; rewrite Reserved; exact (conj (proj2 (Bound x X)) (Caches x X))|].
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
    cbn [physical call_machine] in Eq. unfold child,BufferedOrigin.with_arguments. cbn [call_machine]. rewrite Eq. exact (proj2 (Space x X) b obj B O). }
  assert (Away : forall n g ro, data_cache (rebind w D) n = Some (g,ro) -> forall x, address g <= x < address g+16 -> ~ reserved v x).
  { intros n g ro Cache x X. destruct (row V old j i _ _ Cache) as [k Found].
    assert (Apart0 : ~ reserved base x).
    { exact (entry_cache _ _ _ Pres k g ro Found x X). }
    change (~ reserved base x) in Apart0. rewrite <- Base in Apart0.
    intro R. apply Apart0. exact (subreserved _ _ _ Entry x R). }
  split.
  { constructor.
    - exact (history _ _ _ _ _ _ _ State).
    - exact Bytes.
    - exact (conj Fit Empty).
    - exact Free.
    - intros n b x Pin X L. apply (proj2 (Outer x (or_intror (or_intror (or_introl (ex_intro _ n (ex_intro _ b (conj Pin X)))))))).
      change (reserved base x). rewrite <- Base. exact (subreserved _ _ _ Entry x (proj1 (Reserved x) L)).
    - split.
      + intros n lk al items l flags Item Flag. destruct (definitions _ _ _ _ Static _ _ _ _ _ _ Item Flag) as [g G].
        exists g. split; [exact G|now apply (Local _ _ _ _ Item)].
      + intros n g ro Cache x X. rewrite Reserved. split; exact (Away n g ro Cache x X).
    - exact Origins.
    - do 2 eexists. exact Reg.
    - destruct Locals. constructor; assumption.
    - exact Inline.
    - change (forall x, limit v - stack_slack <= x < stack v + 8 -> mapped v x = true).
      fold v in Limit. rewrite Limit. intros x X. apply Map. left. lia. }
  split.
  { constructor; [eexists; exact Roots|exact Numbers|intros x X; exact (proj2 (Bound x X))|exact Origins|exact Away|exact Stable]. }
  split.
  { destruct Origins as [Records [Listed _]]. constructor.
    - exact (functions _ _ _ _ Static).
    - exact (definitions _ _ _ _ Static).
    - exact Records.
    - exact Listed.
    - change (forall g spec, In (IFunc g) md -> function_interface (module_symbols md) g = Some spec -> stack_depth (bounds spec) <= limit v).
      fold v in Limit. rewrite Limit. exact (depths _ _ _ _ Static). }
  split; [exact Align|]. split; [change (stack v + 8 <= size_modulus S64); lia|]. split.
  { assert (Lent : forall x, SelectRep.lent (BufferedOrigin.lender child) x <-> reserved v x).
    { intro x. unfold BufferedOrigin.lender,BufferedOrigin.buffered,BufferEntry.buffer,child,BufferedOrigin.with_arguments. cbn [call_function call_label call_machine]. unfold f in Label. rewrite Label,String.eqb_refl,Bool.orb_true_r.
      change (limit v - stack_slack <= x < stack v + 8 + 8*0 \/ tls v <= x < tls v + 24 \/ cc v x <-> reserved v x).
      now rewrite Z.mul_0_r,Z.add_0_r. }
    assert (Eq : call_machine (BufferedOrigin.lender child) = v) by (unfold BufferedOrigin.lender; destruct (BufferedOrigin.buffered child); reflexivity).
    unfold confined. rewrite Eq. destruct (Z_le_dec (stack v) (stack thread)) as [Le|Gt].
    { exists thread. split; [exact Le|]. intros x X. rewrite Lent. exact (Bound x X). }
    exists v. split; [apply Z.le_refl|]. intros x X. destruct (Bound _ X) as [Bounds _]. fold v in Bounds. lia. }
  exists words,(live w (kept F) v (call_memory c)),(readonly F),fr.
  split.
  { split; [exact Check|]. split; [exact Enough|]. split; [exact Convert|]. split.
    - unfold SelectImport.buffer_args in Count. rewrite map_length in Count. exact Count.
    - split; [|now split]. exact Args. }
  split; [exact Frame|]. split.
    + cbn [physical call_machine] in Map. fold v in Map.
      change (0 <= limit v - stack_slack /\ (tls v + 24 <= limit v - stack_slack \/ stack v + 8 <= tls v) /\
        forall x, (limit v - stack_slack <= x < stack v + 8 \/ tls v <= x < tls v + 24) -> mapped v x = true).
      fold v in Limit. rewrite Limit,Thread. split; [exact Floor|]. split; [lia|]. intros x X. apply Map. lia.
    + split; [intros t M P; apply narrow_heap; [exact (live_follows w _ _ _ _ _ Heap)|now apply Private]|]. split.
      * intros x X b obj B O. destruct (Small x (protect_reserved _ _ _ _ _ _ _ X) b obj B O) as [Body [Array _]].
        exact (conj Body Array).
      * split.
        { exact Roots. }
        split.
        { intros n g flag Cache. destruct (SelectContext.published _ _ _ _ _ _ _ State n g flag Cache) as (M & N & Hit).
          split; [exact M|]. split; [exact N|]. intros L R. destruct (Hit L R) as (X & Y & Keep & Rest).
          split; [exact X|]. split; [exact Y|]. split; [|exact Rest]. split; [exact Keep|].
          eapply SelectRuntime.registered; [exact Cache|]. unfold SelectRuntime.published,cache_pair. auto. }
        split.
        { apply rules_same. eapply shadow_transport; [exact (cross_rules _ _ _ Entry Cover)|exact Heap|intros b [B _]; exact B|intros k id [Held _]; exact Held|reflexivity|reflexivity|reflexivity|reflexivity|auto]. }
        split; [apply apart_same; exact Small|exact Reg].
Qed.
End Transfer.
