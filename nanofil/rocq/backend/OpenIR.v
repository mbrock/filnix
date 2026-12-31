(** A caller can keep running after a function outside its module returns.
    We give the [[external-call]] its evaluated arguments and let its
    contract choose the result and memory. The caller still chooses the
    destination and the instruction where execution resumes.

    If the callee traps, exits or runs forever, the caller never reaches
    the next instruction. We can still check safety up to the call.
    Only a normal return lets the caller take an [open_step]. We will
    need separate rules to compare the ways a program can stop.

    A library can keep a private [[root]], such as the address of the
    thread's errno cell. The theorem instance fixes these roots for the
    whole run. Each library call can use the entire object, including its
    capability slots, and follow the capabilities it loads transitively.
    It may release a root or any writable heap object reached through it
    while that object is live. *)

From Stdlib Require Import List Relations ZArith Lia.
From Backend Require Import SelectTerms.
From Backend Require LocatedMemory LocatedTyped.
From Nanofil Require Import Term Maps Syntax Values Memory Runtime Semantics Identity ExternalCalls ExternalMachine.
Import ListNotations.
Local Open Scope Z_scope.

Inductive supplied (xs : list Values.word) (globals : list ptr) (m : Memory.mem) : cap -> Prop :=
| argument_cap p : In (WPtr p) xs -> supplied xs globals m (ptr_cap p)
| global_cap p : In p globals -> supplied xs globals m (ptr_cap p)
| loaded_cap c a : supplied xs globals m c -> access_res m a c 8 Read 8 = Some ok ->
    supplied xs globals m (m_aux m a).

Definition effect := genv -> call_site -> list word -> Memory.mem -> outcome -> Memory.mem -> Prop.

(** A checked pointer may name a function that another file defines.
    We require the function table to give that function the same address
    and [[capability]]. A pointer with an [External] capability cannot
    pass the function check. *)
Definition checked_indirect_site (ge : genv) (c : config) (site : call_site) :=
  let fr := c_frame c in let n := site_name site in
  fr_doomed fr = None /\ exists q b,
    fr_at fr = Exec (site_label site)
      (RawCall (site_result site) (Tmp q) (site_args site) :: site_rest site) (site_jump site) /\
    value_x ge (fr_env fr) F (Tmp q) = Some (WPtr (mkPtr b (Fn n))) /\
    function_pointer ge n = Some (mkPtr b (Fn n)) /\
    function_check_res ge (mkPtr b (Fn n)) = Some ok /\
    find_fn ge n = None /\ is_free_name n = false.

Definition open_site ge c site := external_site ge c site \/ checked_indirect_site ge c site.

Lemma site_instruction ge c site : open_site ge c site -> fr_doomed (c_frame c) = None /\
  exists i, fr_at (c_frame c) = Exec (site_label site) (i :: site_rest site) (site_jump site) /\
    (i = Call (site_result site) (Global (site_name site)) (site_args site) \/
     exists q, i = RawCall (site_result site) (Tmp q) (site_args site)).
Proof.
  intros [(D & At & _)|(D & q & b & At & _)]; split; [exact D| |exact D|].
  all: eexists; split; [exact At|eauto].
Qed.

(** The core machine still handles aliases, data objects and deallocation.
    An unresolved call can resume only after all its arguments evaluate. *)
Inductive open_step (E : effect) (ge : genv) : config -> config -> Prop :=
| open_core c d : step_rel ge c d -> open_step E ge c d
| open_return c site xs o m' e : open_site ge c site ->
    map_option (arg_x ge (fr_env (c_frame c))) (site_args site) = Some xs ->
    E ge site xs (c_mem c) o m' ->
    returned_env (site_result site) o (fr_env (c_frame c)) = Some e ->
    open_step E ge c (resume_external c site e m').

Definition open_reachable E ge := clos_refl_trans config (open_step E ge).

Definition open_ir_reaches E ge (call : function_call) ir := exists fr fuel,
  call_frame (call_function call) (call_arguments call) = Some fr /\
  open_reachable E ge (mkConfig fr [] (call_memory call) fuel) ir.

Definition open_ir_finishes E ge (call : function_call) o m := exists fr fuel ir,
  call_frame (call_function call) (call_arguments call) = Some fr /\ fuel < 0 /\
  open_reachable E ge (mkConfig fr [] (call_memory call) fuel) ir /\ final ge ir o /\ c_mem ir = m.

(** To rule out the first import, it suffices to inspect closed prefixes. *)
Theorem closed_reachable E ge init last :
  (forall c site, reachable ge init c -> ~ open_site ge c site) ->
  (open_reachable E ge init last <-> reachable ge init last).
Proof.
  intro Closed. split; intro Run.
  - assert (Extend : forall a b, open_reachable E ge a b -> reachable ge init a -> reachable ge init b).
    { intros a b H. induction H; intro R; auto. destruct H.
      + eapply rt_trans; [exact R|now apply rt_step].
      + exfalso. eapply Closed; eauto. }
    exact (Extend _ _ Run (rt_refl _ _ _)).
  - clear Closed. unfold open_reachable. induction Run; eauto using rt_refl, rt_trans, rt_step, open_core.
Qed.

(** ## What an import can change

    A callee may allocate objects and then publish pointers to them.
    We record each new base before checking the writes and releases.
    The original [[capability|capabilities]] come from the arguments and
    globals, including pointers loaded through readable slots. *)

(** Linux on x86-64 places new user mappings below 2^47 by default,
    even with five-level paging. A program can request a wider range
    by passing a high address hint to mmap. We assume that outside code
    and the runtime do not do this. This platform assumption goes beyond
    the pinned source. See https://docs.kernel.org/arch/x86/x86_64/5level-paging.html.
    Even a zero-byte grant needs a base below the boundary. *)
Inductive grows : Memory.mem -> list oid -> Memory.mem -> Prop :=
| grow_none m : grows m [] m
| grow_heap m align size b bs m' :
    let q := heap_req align size in
    0 <= size <= max_allocation_size -> fresh m q b -> (b < 2^47 /\ b + req_extent q <= 2^47) ->
    grows (allocated m q b) bs m' -> grows m (new_id m b :: bs) m'.

(** A caller that expects a 32-bit integer reads only the low 32 bits.
    The import must return that value with the high bits clear. As for
    an internal call, [returned_env] uses [word_at_class] to narrow it
    again. An import cannot return a [[limit]] snapshot. *)
Definition result_word k x := LocatedTyped.canonical k x /\ LocatedMemory.bounded_word x /\
  match x with WLimit _ _ => False | _ => True end.

Definition result_packet r o ys := match r, o with
  | CVoid, RetVoid => ys = []
  | CResult _ k, Ret x => ys = [x] /\ result_word k x
  | CTuple ds, Rets zs => ys = zs /\ Forall2 result_word (map snd ds) zs
  | _, _ => False end.

(** A global function pointer supplies its function identity. It cannot
    authorize a write because [writable_span] requires an object capability.
    A stack object can supply writable bytes, but [local_effect] allows
    only live heap objects to become empty. A library may obtain their
    capabilities from arguments, globals or its own private roots. *)
Definition E_roots (extra : list ptr) : effect := fun ge site xs m o m' =>
  let offered := supplied xs (extra ++ map snd (ge_globals ge)) m in
  exists born extended sources writes releases ys,
    grows m born extended /\
    (forall s, In s (sources ++ writes) -> offered (ptr_cap (span_ptr s))) /\
    (forall b, In b releases -> offered (Obj b) /\ exists r,
      object_region b (m_regions m) = Some r /\ r_kind r = Heap /\ r_life r = Live /\ addr b <= r_end r) /\
    local_effect sources writes releases born extended m' /\
    LocatedMemory.canonical_memory m' /\ result_packet (site_result site) o ys /\
    Forall (word_authority sources born m) ys.

Definition E_safe := E_roots [].

Definition regions_ok m := objects_fit (m_regions m) /\ freed_empty (m_regions m).
Definition bounded_bases m := forall b r, object_region b (m_regions m) = Some r -> addr b <= 2^48.

(** A retired region ends at its old base. Even if the old bounds were
    inverted, a collision puts that base within the new grant's limit. *)
Lemma grant_bounds m q base : regions_ok m -> fresh m q base ->
  base <= 2^48 -> base + req_extent q <= 2^48 -> regions_ok (allocated m q base).
Proof.
  intros [Fit Empty] [[Pos _] _] Bound End. split; intros i r;
    cbn [allocated m_regions object_region r_id]; destruct (oid_eqb (new_id m base) i) eqn:B.
  - apply oid_eqb_eq in B. subst i. intros [= <-]. cbn [new_id addr r_end]. lia.
  - rewrite lookup_retire. destruct (object_region i _) as [s|] eqn:F; [|discriminate].
    intros [= <-]. unfold retire. destruct (victim q base s) eqn:V; [|exact (Fit _ _ F)].
    split; [exact (proj1 (Fit _ _ F))|]. cbn [r_end].
    unfold victim in V. destruct (req_kind q), (r_kind s), (r_life s); try discriminate.
    unfold collision in V. rewrite Bool.orb_true_iff, Bool.andb_true_iff, Z.eqb_eq, !Z.ltb_lt in V. lia.
  - intros [= <-]. discriminate.
  - rewrite lookup_retire. destruct (object_region i _) as [s|] eqn:F; [|discriminate].
    intros [= <-]. unfold retire. destruct (victim q base s); [|exact (Empty _ _ F)].
    unfold r_base. now rewrite (object_region_base _ _ _ F).
Qed.

Lemma grows_memory m born m' : grows m born m' -> regions_ok m -> regions_ok m' /\
  (bounded_bases m -> bounded_bases m') /\ persists m m' /\
  (forall b r, object_region b (m_regions m) = Some r ->
    ~ In b born /\ (r_kind r <> Heap \/ r_life r = Freed -> object_region b (m_regions m') = Some r)) /\
  (forall b, In b born -> 0 < addr b < 2^64 /\ addr b <= 2^48).
Proof.
  intro G. induction G as [m|m align size base bs m' q Size Fresh End More IH]; intro Ok.
  - split; [exact Ok|]. split; [auto|]. split; [apply persists_refl|]. simpl. intuition.
  - pose proof (proj1 Fresh) as Range.
    assert (Bound : base <= 2^48) by lia.
    destruct (IH (grant_bounds _ _ _ Ok Fresh Bound ltac:(lia))) as (Final & Bases & P & Keep & New).
    split; [exact Final|]. split.
    { intro Old. apply Bases. intros b r. cbn [allocated m_regions object_region r_id].
      destruct (oid_eqb (new_id m base) b) eqn:B; [apply oid_eqb_eq in B; subst b; exact (fun _ => Bound)|].
      rewrite lookup_retire. destruct (object_region b _) as [s|] eqn:F; [intros; exact (Old _ _ F)|discriminate]. }
    split; [eapply persists_trans; [apply allocated_persists|exact P]|]. split.
    + intros b r Found. destruct (Keep _ _ (lookup_old m q base b r Found)) as [NotIn Same].
      split; [intros [E|I]; [exact (proj1 (oid_eqb_neq _ _) (new_distinct _ base _ _ Found) E)|auto]|].
      intro Fixed. assert (U : retire q base r = r).
      { unfold retire,victim. destruct (req_kind q),(r_kind r),(r_life r); intuition congruence. }
      rewrite U in Same. auto.
    + intros b [<-|I]; auto.
Qed.

Theorem E_safe_memory ge site xs m o m' : E_safe ge site xs m o m' -> regions_ok m ->
  LocatedMemory.canonical_memory m' /\ regions_ok m' /\ persists m m' /\
  (bounded_bases m -> bounded_bases m') /\
  forall b r, object_region b (m_regions m) = Some r ->
    r_kind r = Stack \/ r_life r = Freed -> object_region b (m_regions m') = Some r.
Proof.
  intros (born & extended & src & wr & rel & ys & G & _ & Release & Local & Bytes & _) Ok.
  destruct (grows_memory _ _ _ G Ok) as ((Fit & Empty) & Bases & P & Keep & New).
  pose proof Local as (Ids & Regions & _). split; [exact Bytes|]. split.
  - split; intros b r Found;
      destruct (Regions _ _ Found) as (old & Was & [->|(Can & _ & _ & ->)]).
    + exact (Fit _ _ Was).
    + split; [exact (proj1 (Fit _ _ Was))|]. apply in_app_iff in Can as [Free|Born].
      * destruct (Release _ Free) as (_ & obj & Before & _ & _ & Bound).
        exact (Z.le_trans _ _ _ Bound (proj2 (proj1 Ok _ _ Before))).
      * exact (proj2 (New _ Born)).
    + exact (Empty _ _ Was).
    + reflexivity.
  - split.
    + exact (persists_trans _ _ _ P (kept_ids_persists _ _ (local_effect_kept _ _ _ _ _ _ Local) Ids)).
    + split.
      { intros Old b r Found. destruct (Regions _ _ Found) as (obj & Was & _). exact (Bases Old _ _ Was). }
      intros b r Found Protected. pose proof (proj2 (Keep _ _ Found) ltac:(intuition congruence)) as Same.
      destruct (Ids _ _ Same) as (r' & After).
      destruct (Regions _ _ After) as (old & Was & Change).
      rewrite Same in Was. injection Was as <-.
      destruct Change as [->|(_ & Kind & Life & _)]; [assumption|destruct Protected; congruence].
Qed.

(** Checking the end alone can miss a malformed heap object whose base
    lies above its end. Freeing it would move the end past the address
    limit, so we check the order of the bounds before release. *)
Example inverted_region : let b := 2^48 + 1 in
  objects_fit [mkRegion (Oid b O) 0 Heap Live] /\ ~ objects_fit [mkRegion (Oid b O) b Heap Freed].
Proof.
  intros b. split.
  - intros a r. cbn [object_region r_id]. destruct (oid_eqb (Oid b O) a) eqn:B; [|discriminate].
    apply oid_eqb_eq in B. subst a. intros [= <-]. cbn [r_end addr]. unfold b. lia.
  - intro Fit. specialize (Fit (Oid b O) (mkRegion (Oid b O) b Heap Freed) eq_refl). unfold b in Fit. cbn [r_end] in Fit. lia.
Qed.
