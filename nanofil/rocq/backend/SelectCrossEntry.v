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

Lemma cross_origins w md o F c : let s := call_machine o in
  static_link w md s (limit s) -> outermost w o s (limit s) -> outer F = s ->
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
    + intros x X. destruct (image_space _ _ _ _ Outer x X) as [Map Away]. split.
      * now rewrite (proj2 (Same x X)).
      * intro Y. apply Away. change (reserved s x). rewrite <- Base. exact (subreserved _ _ _ Entry x Y).
Qed.

(** A call may be the last use of a pointer. The caller still has its
    [[lower]] in a slot, even when the argument travels in a register.
    We follow that word through the two copies of the argument list. *)
Lemma packet_sources w F c rc s before e args zs :
  let v := call_machine c in let m := call_memory c in let f := call_function c in
  SelectMixed.mixed rc s before e (home_lower w (kept F) m (readonly F) v) args (call_arguments c) zs ->
  map fst (fn_params f) = map arg_class args ->
  SelectMixedWire.packet (Abi.fast_args args) zs v (stack v+8) -> SelectRep.intact rc s before v ->
  (forall n d, In (Arg P (Tmp n)) args -> slot (rc_cx rc) (KLower (KTmp n)) = Some d ->
    traced_slot w v (saved_origin v) (word_at v (at_slot s d))) -> argument_sources w F c.
Proof.
  intros v m f Given Params Input Keep Slots.
  set (R := fun lw cap => cap = CNone \/ traced_slot w v (saved_origin v) lw).
  assert (Strong : SelectMixed.mixed rc s before e R args (call_arguments c) zs).
  { clear Params Input. revert Slots.
    induction Given as [|k half src x args xs zs Width Read Tail IH|src x lw cap args xs zs Read Val Wrap Home Tail IH]; intro Slots.
    - constructor.
    - eapply SelectMixed.scalar; [exact Width|exact Read|]. apply IH. intros n d I. apply Slots. now right.
    - eapply SelectMixed.pointer; [exact Read|exact Val|exact Wrap| |apply IH; intros n d I; apply Slots; right; exact I].
      unfold R. destruct src as [n|z|g].
      + destruct Read as [_ (d & At & _ & ->)]. right. specialize (Slots n d (or_introl eq_refl) At).
        unfold word_at in Slots. rewrite (read_at_agree S64 _ _ _ (Keep _ (or_introl (ex_intro _ _ (ex_intro _ _ (conj At eq_refl)))))) in Slots.
        exact Slots.
      + left. specialize (Val (mkGenv nil nil (fun _ _ => None))). inversion Val. reflexivity.
      + contradiction. }
  pose proof (import_received _ _ _ _ _ _ _ _ f (Amd64AuditWorld.World v m (readonly F) (fun _ => CNone))
    Strong Params Input) as Packet.
  split.
  2: { intros n p k i Bound addr low At Read Cap _. specialize (Packet n).
       unfold f in Packet. rewrite At,Bound in Packet. destruct Packet as [_ (lw & Word & [Null|Trace])]; [congruence|].
       change (incoming (Amd64AuditWorld.World v m (readonly F) (fun _ => CNone)) low = Some (Values.addr i)) in Read.
       rewrite Read in Word. injection Word as <-. now left. }
  intros n p b Bound addr low At Read Cap _. specialize (Packet n). unfold f in Packet. rewrite At,Bound in Packet.
  destruct Packet as [_ (lw & Word & [Null|Trace])].
  - rewrite Cap in Null. unfold object_cap in Null. destruct (readonly F b); discriminate.
  - apply SelectRuntime.direct. change (incoming (Amd64AuditWorld.World v m (readonly F) (fun _ => CNone)) low = Some (Values.addr b)) in Read.
    rewrite Read in Word. injection Word as Eq. now subst lw.
Qed.

Lemma live_packet w F c : wire F = args_of (call_function c) -> packet_at F w c ->
  argument_sources w F c -> public_packet w c (live w (kept F) (call_machine c) (call_memory c)) (readonly F).
Proof.
  unfold packet_at,public_packet. cbn zeta. intros Wire Packet [Sources Handles] n. specialize (Packet n). rewrite Wire in Packet.
  destruct (lookup n (args_of _)) as [[k loc|addr low]|] eqn:L,(lookup n (bindings _ _)) as [[i|p|d]|] eqn:E; try exact Packet.
  destruct Packet as [Addr (lw & Read & Home)]. split; [exact Addr|]. exists lw. split; [exact Read|].
  destruct Home as [[[Root [Null|Keep]]|Redirect]|[Fn|(k & i & Cap & Eq & Held)]];
    [left; left; auto| |left; now right|right; now left|].
  2: { right. right. exists k,i. split; [exact Cap|]. split; [exact Eq|]. split; [exact Held|].
       apply (Handles n p k i E addr low L); [now rewrite <- Eq|exact Cap|exact Held]. }
  left. left. split; [exact Root|]. destruct Keep as (key & Cap & Kept).
  right. exists key. split; [exact Cap|]. split; [exact Kept|].
  assert (AddrKey : lw = Values.addr key).
  { inversion Root as [|i reg Found]; unfold object_cap in *; destruct (readonly F key); try congruence; destruct (readonly F i); congruence. }
  apply (Sources n p key E addr low L); [now rewrite <- AddrKey|exact Cap|exact Kept].
Qed.

(** The caller cannot tell where the other file keeps its globals.
    The loader supplies the function addresses, data caches and frame
    records. It distinguishes local definitions from imports. The
    runtime keeps imported data live and reserves space for local
    objects without disturbing the heap. The caller uses the linked
    signature to identify a fixed argument list and checks that the
    callee can subtract its frame size without wrapping. *)
Definition cross_file_entry w md o c := let s := call_machine o in let f := call_function c in
  static_link w md s (limit s) /\
  (forall n g sig, local_fast md n g sig -> exists entry, fast_object w n = Some (sig,entry)) /\
  (forall n, outside_name md n -> imported w n = true /\ exists b, function_lower w n = Some b) /\
  (forall n lk a items, In (IData n lk a items) md -> existsb (name_eqb n) (imported_data_names w) = false) /\
  (forall n, value_only_import md n ->
    (exists g flag obj, imported_data w n = Some (g,flag) /\
      object_region (global_id (payload_base g)) (m_regions (call_memory c)) = Some obj /\
      r_kind obj = GlobalData /\ r_life obj = Live) \/
    (imported w n = true /\ exists b, function_lower w n = Some b)) /\
  (** A function in another file starts placing its locals at the beginning
      of the same range. The caller cannot leave live objects there. *)
  local_requirements w md c /\
  In (IFunc f) md /\ variadic_func f = false /\
  exists spec, function_interface (module_symbols md) f = Some spec /\
    call_label c = symbol spec /\ 8 <= stack_depth (bounds spec) <= stack (call_machine c) + 16.

(** A freed region has no pointer positions. Every shadow retained at
    entry therefore leads from a live owner to the handle it marks. *)
Lemma live_follows w K m ro arr v : heap_on K m ro arr v ->
  follows K m (traced w K v (saved_origin v) m) (marked w K v (saved_origin v) m).
Proof.
  intro Heap. split; [|exact (through_shadow w K v (saved_origin v) m)].
  intros b obj a k i Trace B Found Pos Cap. right. right. exists b,obj,a.
  assert (Life : r_life obj = Memory.Live).
  { destruct (r_life obj) eqn:Life; [reflexivity|].
    pose proof (freed_end _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ B Found) Life).
    unfold Amd64Published.pointer_position in Pos. lia. }
  auto 8.
Qed.

(** A frozen slot or array element is itself a path to the handle.
    The header gives the nonzero address needed to follow that path. *)
Lemma live_pin w K m ro arr v D : heap_on K m ro arr v -> caller_roots w (live w K v m) v m ->
  (forall k i, handle_pins D k i <-> frozen (private D) v (addr i) /\ handles K k i) ->
  forall k i, handle_pins D k i -> frozen (private D) v (addr i) /\ handles (live w K v m) k i.
Proof.
  intros Heap Roots Pins k i Pin. destruct (proj1 (Pins k i) Pin) as [Word Held].
  split; [exact Word|]. split; [exact Held|].
  destruct (special_headers _ _ _ _ _ Heap k i Held) as [[RangeH _] _].
  destruct (proj1 (frozen_source w v v _ _ (saved_origin v) (private D) i Roots
    ltac:(intros; repeat split; reflexivity) ltac:(intros; repeat split; try reflexivity; assumption)
    ltac:(intros; auto) ltac:(auto) Word) ltac:(lia)) as [Slot|Array]; [now left|right; now left].
Qed.

Theorem cross_ready w src md o F c thread D caller_rt {rt code} (a : line_addresses rt code) :
  let base := call_machine o in let v := call_machine c in
  validated src -> ready w src o -> honest w caller_rt -> cross_file_entry w md o c ->
  outer F = base -> loan F = lent o -> stack v < stack base -> wire F = args_of (call_function c) ->
  entered F w c -> surviving base v -> rows w src base v (top v) -> mapped_slots w base (kept F) (call_memory c) v ->
  argument_sources w F c -> SelectImport.registered_at w thread c F D ->
  sites_for (rebind w D) md c a -> ready_at_link (rebind w D) md c a.
Proof.
  intros base v Valid Ready Honest (Static & Fast & Imports & Local & Values & Locals & Member & Fixed & spec & Plan & Label & Range)
    Base Loan Nested Wire Entry Links Rows Slots Args ((Bound & Numbers & Caches & Typed & Space & Hidden & Active) & _ & _ & _ & Pins & HPins) Sites. split; [|exact Sites].
  destruct (ready_entered _ _ _ _ Honest Ready) as (_ & Outer & _).
  pose proof Entry as (_ & Low & _ & Back & _ & Limit & Thread & Depth & State & Free & _ & _ & _ &
    Bytes & Fit & Empty & Classes & Packet).
  assert (Below : stack v < stack (outer F)) by now rewrite Base.
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta. rewrite Base in Meta,Limit,Thread,Back,Depth. rewrite Loan in Back.
  rewrite Limit in Low. fold v in Low,Thread,Depth.
  destruct (cross_scan w src o v _ _ Valid Ready Back Links Meta ltac:(fold base; lia) Thread Rows Slots) as (Scan & Aux & Cover).
  fold base in Cover. rewrite <- Base in Cover. pose proof (cross_apart _ _ _ Entry Cover) as Apart.
  pose proof (private_inside_heap _ _ _ Entry) as Private.
  pose proof (Private v eq_refl (fun _ _ => conj eq_refl eq_refl)) as Heap.
  pose proof (narrow_apart _ _ _ _ _ _ _ (traced w (kept F) v (saved_origin v) (call_memory c))
    (marked w (kept F) v (saved_origin v) (call_memory c)) Apart Heap) as Small.
  pose proof (live_follows w _ _ _ _ _ Heap) as Follow.
  pose proof (initial_cc _ _ _ Ready) as Inline.
  constructor.
  - split.
    + split; [exact Member|]. exists spec, (Amd64AuditWorld.World v (call_memory c) (readonly F) (fun _ => CNone)).
      refine (conj Plan (conj Label (conj eq_refl (conj eq_refl (conj _ Fixed))))).
      destruct (cross_entry _ _ _ Entry Below _ _ _ Outer Base Loan _ Range) as [Check Map].
      split; [exact Check|]. split; [|rewrite <- Limit in Low; exact (conj Low Map)].
      exists (live w (kept F) v (call_memory c)). split; [intros t M P; apply narrow_heap; [exact Follow|now apply Private]|]. split.
      * intros x X b obj B O. destruct (Small x (protect_reserved _ _ _ _ _ _ _ X) b obj B O) as [Body [Array _]].
        exact (conj Body Array).
      * split; [exact (cross_inputs _ _ _ Entry Below _ _ _ Outer Base Loan _ Inline (fun _ H => proj1 H))|].
        split.
        { apply import_map. split; [exact (scan_small _ _ _ _ _ _ _ Scan)|].
          pose proof (proj2 (proj1 (import_map _ _ _ _) (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (cross_rules _ _ _ Entry Cover))))))) as [Roots Cells].
          split; [now apply roots_same|exact Cells]. }
        split; [exact (live_packet _ _ _ Wire Packet Args)|]. split.
        { intros n g flag Cache. destruct (SelectContext.published _ _ _ _ _ _ _ State n g flag Cache) as (M & N & Hit).
          split; [exact M|]. split; [exact N|]. intros L R. destruct (Hit L R) as (X & Y & Keep & Rest).
          split; [exact X|]. split; [exact Y|]. split; [|exact Rest]. split; [exact Keep|].
          eapply SelectRuntime.registered; [exact Cache|]. unfold SelectRuntime.published,cache_pair. auto. }
        split; [exact (cross_origins _ _ _ _ _ Static Outer Base Entry)|]. split.
        { apply rules_same. eapply shadow_transport; [exact (cross_rules _ _ _ Entry Cover)|exact Heap|intros b [B _]; exact B|intros k i [Held _]; exact Held|reflexivity|reflexivity|reflexivity|reflexivity|auto]. }
        split; [apply apart_same; exact Small|]. split; [intros x X; exact (conj (proj2 (Bound x X)) (Caches x X))|].
        split; [exact Numbers|]. split.
        2: { split; [exact (scan_typed _ _ _ _ _ _ Heap (proj1 Scan) Aux Numbers Typed)|].
             split.
             2: { split; [|split; [intros b B [Keep _]; exact (Hidden b B Keep)|exact Active]].
                  exact (live_pin w _ _ _ _ _ D Heap
                    (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (cross_rules _ _ _ Entry Cover))))) HPins). }
             intros i Pin. destruct (proj1 (Pins i) Pin) as [Word [I [obj Fnd]]].
             split; [exact Word|]. split; [split; [exact I|]|now exists obj].
             pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ I Fnd)).
             refine (proj1 (frozen_trace w v v _ _ (kept F) (call_memory c) (saved_origin v) (private D) i
               (scan_roots _ _ _ _ Scan Aux (proj1 (proj2 (proj2 (cross_rules _ _ _ Entry Cover))))) _ _ _ _ Word) ltac:(lia)); intros; repeat split; try reflexivity; assumption. }
        intros x X. split.
        { intros (k & i & [Held _] & InWord). apply (proj1 (Space x X)). now exists k,i. }
        intros b obj [B _] O. unfold in_array,box_at,arrays_of. rewrite (proj2 (array_on _ _ _ _ _ (before _ _ _ Entry) b obj B O)).
        exact (proj2 (Space x X) b obj B O).
    + split; [exact Classes|]. intros g i G I. rewrite Limit. exact (depths _ _ _ _ Static g i G I).
  - exact (history _ _ _ _ _ _ _ State).
  - intros n b x Pin X L. apply (proj2 (image_space _ _ _ _ Outer x (or_intror (or_intror (ex_intro _ n (ex_intro _ b (conj Pin X))))))).
    change (reserved base x). rewrite <- Base. exact (subloan _ _ _ Entry Below x L).
  - exact Bytes.
  - exact (conj Fit Empty).
  - exact Free.
  - split.
    + intros n lk al items l flags Item Flag. destruct (definitions _ _ _ _ Static _ _ _ _ _ _ Item Flag) as [g G].
      exists g. split; [exact G|now apply (Local _ _ _ _ Item)].
    + intros n g ro Cache x X. pose proof (proj2 (cache_space _ _ _ _ Outer n g ro Cache x X)) as Away.
      change (~ reserved base x) in Away. rewrite <- Base in Away.
      split; intro L; apply Away; [exact (subloan _ _ _ Entry Below x L)|exact (subreserved _ _ _ Entry x L)].
  - exact (functions _ _ _ _ Static).
  - exact Fast.
  - exact Imports.
  - exact Values.
  - exact (private_rebased _ _ _ _ _ _ Outer Base Entry).
  - unfold v in Thread. rewrite Thread. exact (scalar_writes _ _ _ _ Outer).
  - unfold v in Thread. rewrite Thread. exact (pointer_writes _ _ _ _ Outer).
  - destruct Locals. constructor; assumption.
  - destruct Inline as [Size Buffer]. unfold inline_space,cc. cbn zeta. fold v. rewrite Thread.
    split; [exact Size|]. intros x X. destruct (Buffer x X) as [Read ApartStack].
    split; [exact (eq_trans (Back x (or_intror (or_intror X))) Read)|].
    unfold v. rewrite Limit. fold v. unfold base in *. lia.
  - destruct (Z_le_dec (stack v) (stack thread)) as [Le|Gt]; [now exists thread|].
    exists v. split; [apply Z.le_refl|]. intros x X. destruct (Bound _ X) as [Bounds _]. fold v in Bounds. lia.
Qed.
