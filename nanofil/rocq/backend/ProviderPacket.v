(** A buffered library call writes its result and [[lower]] into two
    packet cells. The caller must recover its stack and all earlier
    [[root|roots]] even when the result exposes a new object. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import Amd64Checks Amd64NativeHeap Asm Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Flow
  Amd64ProcedureLoop Amd64File Gimso SelectRep SelectRuntime SelectStack SelectRetained
  SelectContext SelectFramed SelectFramedSafety SelectImport SelectMap SelectMapKeep
  SelectFootprint ImageViews SelectCrossEdge.
From Backend Require LibraryMixed LockHelpers.
From Backend Require Import SelectGenericSend SelectIndirectLink SelectLibrary OpenIR.
From Backend Require BufferedOrigin LibraryGeneric SelectRebind.
From Backend Require ProviderReply ProviderFast PrivateHeap LinkedIR DirectManifest NextChoice LibraryOffer Joint SelectFile.
From Stdlib Require Fin.
Local Open Scope Z_scope.

(** The provider joins its objects to the caller's heap before writing
    the packet. It must keep the promoted objects clear of hidden rows
    and saved stack bytes. The caller supplies the old frame chain. *)
Definition reply shared F D c u t out (payload : tracked -> (oid -> bool) -> Prop) :=
  let s := call_machine c in let m := call_memory c in
  exists P flag arr, let J := ProviderHistory.promote (kept F) P in
  payload J flag /\
  (forall i, kept F i -> flag i = readonly F i) /\
  (forall i r, object_region i (m_regions m) = Some r -> r_life r = Freed -> flag i = readonly F i) /\
  (forall i, P i -> ~ hidden D i) /\ separated D J out arr t /\
  (exists base, call_machine base = outer F /\ keeps_heap shared (kept F) (fun d => d = base)
    s u m (readonly F) (arrays F) J m flag arr) /\
  ProviderReply.helper (outer F) J flag m u out t /\
  lock_state shared (bytes u) (tls (outer F)) = released /\
  lock_state shared (bytes t) (tls (outer F)) = released /\
  represents_memory shared t out /\ cache_state shared J out flag t /\ metadata_kept shared s t /\
  (forall x, stack s + 8 <= x -> bytes t x = bytes s x) /\
  stack t = stack s + 8 /\ get_reg S64 RBP t = get_reg S64 RBP s /\
  (forall r, In r callee_saved_hregs ->
    get_reg S64 (Amd64AllocatedHome.home_register r) t = get_reg S64 (Amd64AllocatedHome.home_register r) s) /\
  top_link s t = top_link s s /\ word_at t (tls (outer F)) = limit (outer F) /\
  Z.land (get_reg S8 RAX t) 1 = 0.

(** The same stack argument covers a pointer reply and a helper that
    stores an error code before returning an integer. *)
Lemma deliver shared F D b xs m u k t out site outcome thread args : let c := invoke b xs m u k in
  continuation F = k -> valid_context shared F c -> entered_generic F shared c args ->
  registered_generic shared thread c F D ->
  forall payload, reply shared F D c u t out payload ->
  (forall (J : tracked) flag, payload J flag -> exists body,
    library_payload (rebind shared D) J out flag c t (site_result site) body outcome) ->
  library_delivery F (rebind shared D) c k t site outcome out.
Proof.
  intros c Cont (Links & _ & _ & ((ls & End) & Frames) & Words & _)
    (Pc & _ & _ & Back & _ & TLS & _ & Heap & _)
    ((Bound & Number & _ & Roots & _ & Hide & _) & _ & _ & _ & Pins & Handles) payload
    (part & flag & arr & Payload & Flags & Dead & Visible & Apart & (base & Base & Keep) &
      Step & Start & Lock & Next & Cache & Meta & Bytes & SP & BP & Saved & Top & Limit & Ok) Decode.
  set (s := call_machine c) in *. set (J := ProviderHistory.promote (kept F) part) in *.
  pose proof Heap as [_ _ _ _ _ _ _ Metadata].
  rewrite <- Base in Heap, Step, Start, Lock.
  destruct (ProviderReply.packet shared base (fun d => d = base) (kept F) m (readonly F) (arrays F) s J flag arr u out t
    Heap eq_refl Keep Step (eq_trans Lock (eq_sym Start))) as (Regions & Stored & Protected & Shadows).
  rewrite Base in Lock, Stored, Protected, Shadows.
  assert (Map : mapped t = mapped s) by (destruct Step as (v & A & B & _); exact (eq_trans B A)).
  assert (Rest : restored c k t).
  { split; [now rewrite <- Cont|]. split; [change (stack t = wrap S64 (stack s+8)); rewrite <- SP; symmetry; apply wrap_small,get_reg_range|]. auto. }
  assert (High : forall x, stack s + 8 <= x -> word_at t x = word_at s x).
  { intros x X. apply read_at_agree. intros i I. apply Bytes; lia. }
  set (h := top_link (outer F) s). set (a := word_at s (h+8)).
  assert (Head : top_link (outer F) t = h) by (unfold h,top_link; rewrite <- TLS; exact Top).
  assert (H : top s = h) by (change (top_link s s = h); unfold h,top_link; now rewrite TLS).
  assert (Floor : forall p o, frame_chain s h a p o -> stack s + 8 <= p)
    by (intros p o Path; exact (proj1 (Frames p o Path))).
  assert (Origin : h <> 0 -> word_at t (h+8) = a).
  { intros NZ. apply High. pose proof (Floor _ _ (current _ _ _ NZ)). lia. }
  destruct (same_chain s t h a ls End) as [Chain Lift].
  { intros p o Path. pose proof (Floor _ _ Path). split; [apply High|intros; apply High]; lia. }
  assert (Lift' : forall p o, frame_chain t h (word_at t (h+8)) p o -> frame_chain s h a p o).
  { intros p o Path. apply Lift. rewrite <- Origin; [exact Path|induction Path; assumption]. }
  exists J,flag,arr. split; [now symmetry|]. split; [exact Rest|].
  split.
  { intros p o Path. change (frame_chain t (top s) (word_at t (top s+8)) p o) in Path.
    rewrite H in Path. apply Lift' in Path. pose proof (Floor _ _ Path) as P.
    destruct (Links p o ltac:(change (frame_chain s (top s) (word_at s (top s+8)) p o); now rewrite H)) as (A & B & C & E & G).
    change (listed shared o (word_at s o)) in C.
    split; [exact A|]. split; [exact B|]. split.
    - change (listed shared o (word_at t o)). now rewrite (proj1 (counts_kept _ _ _ _ Meta C)).
    - split; [exact E|]. rewrite High by lia. exact G. }
  split; [exact Ok|]. split; [exact (Decode J flag Payload)|].
  split.
  { constructor.
    - exact Next.
    - change (coherent t (lock_state shared (bytes t) (tls (outer F)))). rewrite Lock. apply LockHelpers.clean.
    - change (caches_apart (outer F) (lock_state shared (bytes t) (tls (outer F)))). rewrite Lock. intros g Bad. contradiction.
    - exact Stored.
    - exact Cache.
    - apply SelectRebind.apart_same. exact Protected.
    - apply SelectRebind.rules_same. exact Shadows.
    - intros x X. split; [rewrite (proj1 (Meta x X)); exact (proj1 (Metadata x X))|rewrite Map; exact (proj2 (Metadata x X))]. }
  split; [exact Lock|]. split; [intros x X; rewrite Map; exact (Back x X)|]. split; [exact Limit|].
  split.
  { split; [|split; [intros id Word j obj Eq Live At; split; [now left|exists obj; now rewrite Regions]|intros kind id _ Held; exact Held]].
    change (all_slots shared J out t (tls (outer F)) (stack t) (top_link (outer F) t)
      (word_at t (top_link (outer F) t+8))). rewrite Head,SP.
    split; [split; [now exists ls|]|].
    - intros p o Path. specialize (Frames p o (Lift' _ _ Path)).
      destruct Frames as (Lo & P & Q & Apart' & NZ & O & List & A & B & C & Size & Slots).
      destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Cnt).
      unfold frame_map. cbn zeta. rewrite Eq; unfold accessible; rewrite Map. unfold frame_apart_at,ordinary.
      rewrite (proj1 (Cnt 16 ltac:(auto))), (proj1 (Cnt 36 ltac:(auto))), (proj1 (Cnt 40 ltac:(auto))).
      exact (conj Lo (conj P (conj Q (conj Apart' (conj NZ (conj O (conj List (conj A (conj B (conj C (conj Size Slots))))))))))).
    - intros p o Path i I. apply Lift' in Path. pose proof (Floor _ _ Path).
      destruct (Frames p o Path) as (_ & _ & _ & _ & _ & _ & List & _).
      destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Cnt).
      unfold ordinary in I. rewrite Eq,(proj1 (Cnt 16 ltac:(auto))),(proj1 (Cnt 36 ltac:(auto))),(proj1 (Cnt 40 ltac:(auto))) in I.
      rewrite High by lia. eapply (classified_more shared (kept F) J); [exact Meta| |intros kind id Held; exact Held|exact (Words _ _ Path i I)].
      intros id obj Kept At. split; [now left|exists obj; now rewrite Regions]. }
  split; [|unfold SelectRuntime.preserves, SelectLocalSpace.room; cbn [rebind local_space]; destruct (local_space shared); now rewrite Regions]. constructor.
  - intros x X. split; [apply Bytes; exact (proj1 (proj1 (Bound x X)))|now rewrite Map].
  - intros p cap Root. rewrite High by (apply (proj1 (proj1 (Bound p (proj1 (Number p cap Root) p ltac:(lia)))))).
    exact (home_change shared _ J m out _ flag s t _ _ (Roots p cap Root) Regions
      (fun i Y => conj (or_introl Y) (Flags i Y)) (fun _ _ Held => Held) Dead Meta).
  - exact Apart.
  - change (surviving s t). intros p o Path. unfold linked_frame,saved_origin in Path. rewrite H in Path.
    assert (NZ : h <> 0) by (induction Path; assumption).
    rewrite (proj2 (Z.eqb_neq _ _) NZ) in Path. pose proof (Floor _ _ Path) as P.
    split; [now apply High|]. split; [apply High; lia|]. intros q X. split; [|unfold accessible; now rewrite Map].
    apply High. exact (storage_floor s (stack s+8) p o q (stack s+8) (Z.le_refl _) ltac:(lia) X).
  - intros id Pin. destruct (proj2 (proj1 (Pins id) Pin)) as [K [r At]]. split; [now left|exists r; now rewrite Regions].
  - intros id Hid [Old|New]; [exact (Hide id Hid Old)|exact (Visible id New Hid)].
  - intros kind id Pin. exact (proj2 (proj1 (Handles kind id) Pin)).
Qed.

(** The packet contains the pointer bits and the object's base address.
    The provider identifies a live object in the enlarged heap. *)
Definition pointer s t m p (J : tracked) flag :=
  8 <= get_reg S64 RDX t /\ exists b r, J b /\ object_region b (m_regions m) = Some r /\
  r_life r = Live /\ ptr_cap p = object_cap b (flag b) /\ cell_at s t 0 (ptr_addr p) (Values.addr b).

(** The two cells determine the IR pointer. The caller's entry supplies
    canonical memory, and the data word bounds the pointer address. *)
Lemma receive extra ge w F D binding xs m u k t site p thread args : let c := invoke binding xs m u k in
  In p extra -> Abi.result_ret (site_result site) = RClass P -> fn_ret (callee binding) = RClass P ->
  continuation F = k -> valid_context w F c -> entered_generic F w c args -> registered_generic w thread c F D ->
  reply w F D c u t m (pointer (call_machine c) t m p) ->
  library_delivery F (rebind w D) c k t site (Ret (WPtr p)) m /\ E_roots extra ge site xs m (Ret (WPtr p)) m.
Proof.
  intros c Root Result Return Cont Valid Enter Reg Reply. split.
  - refine (deliver _ _ _ _ _ _ _ _ _ _ _ _ _ _ Cont Valid Enter Reg _ Reply _).
    intros J flag (Size & b & r0 & B & At & Live & Cap & Cell).
    exists (Ret (WPtr p)). split.
    + destruct (site_result site); try discriminate. exact (conj Size (proj2 (get_reg_range S64 RDX t))).
    + exists (ptr_addr p),(Values.addr b),(ptr_cap p). split; [exact Cell|]. split.
      * rewrite Cap. left. left. split; [econstructor; exact At|right; now exists b].
      * split; [cbn [invoke call_function callee fn_ret]; rewrite Return; now destruct p|].
        destruct (site_result site) as [|n cl|ds]; try discriminate. injection Result as ->. now destruct p.
  - destruct Enter as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Canon & _).
    destruct Reply as (part & flag & arr & (_ & b & r0 & _ & _ & _ & _ & Bits & _) & _).
    assert (Bound : LocatedMemory.pointer_bound p) by (unfold LocatedMemory.pointer_bound; rewrite <- Bits; apply read_at_range).
    exact (ProviderFast.effect extra ge site xs m p Root Canon Result Bound).
Qed.
(** The manifest fixes the callee's result. The call site must also
    read a pointer. The helper may instead report a permitted stop. *)
Theorem getter {count : nat} extra (raw : Fin.t count -> file) V providers
    (library : Fin.t count -> LibraryOffer.manifest) i caller origin how name p :
  let A := NextChoice.image raw (DirectManifest.owner providers) V i in
  let w := active_world V i caller in
  In p extra ->
  (forall r obj key, library i name = Some r -> function_lower w name = Some obj ->
    external_at (addr A) (LibraryMixed.destination r) = Some key ->
    generic_header w obj (LibraryMixed.destination r) /\ LibraryMixed.result r = RClass P /\
    let b := LibraryGeneric.binding_for (env A) name r key in
    forall site xs m pc u F thread D, site_name site = name ->
      BufferedOrigin.generic_ask w (program A) (addr A) (LibraryGeneric.only (env A) name r key)
        origin how site b xs m pc u F thread D ->
      let c := invoke b xs m u (address_of (addr A) (S pc)) in
      match call_helper (rt A) key u with
      | Some t => Abi.result_ret (site_result site) = RClass P /\
          reply w F D c u t m (pointer (call_machine c) t m p)
      | None => exists why, helper_stop (rt A) key u = Some why /\ SelectFile.runtime_exception (RuntimeStop key why) u
      end) ->
  Joint.buffered_generic_roots (extra:=extra) raw V providers library i caller origin how name.
Proof.
  intros A w Root Run r obj key Row Lower Key.
  destruct (Run r obj key Row Lower Key) as (Header & Return & Service). split; [exact Header|].
  intros site b xs m pc u F thread D Ask.
  pose proof Ask as Entry.
  destruct Ask as (Binding & _ & _ & _ & _ & _ & _ & _ & _ & _ & Cont & _ & Valid & _ & Enter & Reg).
  unfold LibraryGeneric.only in Binding. destruct (term_eqb _ _) eqn:E; [|discriminate]. injection Binding as <-.
  apply term_eqb_eq in E. specialize (Service site xs m pc u F thread D E Entry).
  unfold library_answer. cbn zeta. fold A w. cbn [LibraryGeneric.binding_for symbol_name].
  destruct (call_helper (rt A) key u) as [t|]; [|exact Service].
  destruct Service as [Result Reply]. exists (Ret (WPtr p)),m.
  destruct (receive extra (env A) w F D (LibraryGeneric.binding_for (env A) name r key) xs m u _ t site p thread _
    Root Result Return Cont Valid Enter Reg Reply)
    as [Delivered Effect].
  split; [exact Delivered|]. split; [exact (conj Effect (fun _ _ _ _ _ => eq_refl))|].
  exact (LinkedIR.E_safe_boundary _ _ _ _ _ _ (PrivateHeap.effect_arguments _ _ _ _ _ _ _ Effect)).
Qed.
