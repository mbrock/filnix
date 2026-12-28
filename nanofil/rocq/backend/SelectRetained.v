(** A collector can reclaim an object even though the IR remembers its
    address. At each instruction boundary we keep a set of objects that
    includes every pointer the active frame or a suspended caller still
    needs. At a [[poll]], the proof must also show how the collector can
    find these objects from the frame links. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics Walk.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64NativeHeap Amd64StaticUsesLines Amd64AuditWorld
  Amd64AuditInterface Amd64Aux Amd64Published Amd64File Amd64Procedure Amd64AllocatedHome Located LocatedAllocation
  LocatedNeed Gimso SelectHeap SelectRep SelectFootprint SelectRuntime SelectDriver.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The objects a frame can still use

    A dead temporary can share a slot with a different value. We ask
    about pointers only where the located machine can still read them.
    A helper proof keeps the same witnesses until the helper returns. *)

Definition demands K md l := forall fr, In fr (lc_frame l :: map fst (lc_callers l)) ->
  forall n p, needed (lf_fn fr) (lf_at fr) n ->
    read_temp (lo_place (layout_of md) (lf_fn fr)) (lf_store fr) n P = Some (WPtr p) ->
    consumed K (lc_mem l) (ptr_cap p).

Record retained_on w md c l v K ro arrays : Prop := {
  history_at : represents_memory w v (lc_mem l);
  locks_at : coherent v (lock_state w (bytes v) (tls (call_machine c)));
  caches_at : caches_apart (call_machine c) (lock_state w (bytes v) (tls (call_machine c)));
  objects_at : private_heap (call_machine c) K (lc_mem l) ro arrays v;
  data_at : cache_state w K (lc_mem l) ro v;
  needed_at : demands K md l
}.

Definition retained w md c l v := exists K ro arrays, retained_on w md c l v K ro arrays.

(** The current instruction families keep the same object set across
    a poll. We can therefore remember the origin of every lower still
    in the active store, even when its name has died. *)
Definition lowers K m (st : store) := forall h cap, st h = CCap cap -> consumed K m cap.

Definition resident w md c l v := exists K ro arrays, retained_on w md c l v K ro arrays /\
  lowers K (lc_mem l) (lf_store (lc_frame l)).

Lemma lower_read K m st pm n p : lowers K m st -> read_temp pm st n P = Some (WPtr p) -> consumed K m (ptr_cap p).
Proof.
  intros All Read. unfold read_temp in Read. destruct (st (pm_home pm n)) as [[a| |]| |]; try discriminate.
  destruct (st (pm_lower pm n)) as [| |cap] eqn:Cell; try discriminate. injection Read as <-. exact (All _ _ Cell).
Qed.

(** ## Entry arguments supply the first roots

    An unbound name can share a home with a parameter. A [[capability]]
    in that home must still come from some pointer argument, because the
    entry store fills unused homes with integer words. *)

(** The environment binds only values that came in through the packet. *)
Local Lemma bound_argument f xs fr n x : call_frame f xs = Some fr ->
  lookup n (fr_env fr) = Some x -> In x xs.
Proof.
  unfold call_frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks f); [discriminate|].
  intros E. injection E as <-. cbn [fr_env].
  assert (Bound : forall (ps : list (class * name * Values.word)) e,
    lookup n (fold_left (fun e px => put (snd (fst px)) (snd px) e) ps e) = Some x ->
    lookup n e = Some x \/ exists param, In (param,x) ps).
  { induction ps as [|[param y] ps IH]; intros e Eq; [now left|].
    destruct (IH _ Eq) as [Here | (q & There)].
    - rewrite lookup_put in Here. destruct (name_eqb _ _); [|now left].
      injection Here as Eqx. right. exists param. left. now rewrite <- Eqx.
    - right. exists q. now right. }
  intros Lookup. destruct (Bound _ _ Lookup) as [Empty | (param & Pair)]; [discriminate|].
  apply in_combine_r in Pair. rewrite <- (firstn_skipn (length (fn_params f)) xs).
  apply in_or_app. now left.
Qed.

(** A [CCap] cell must be the lower of a bound pointer, hence it comes
    from an argument. Even a name that aliases a parameter cannot read
    a new capability from that parameter's primary word. *)
Local Lemma entry_cap pm e st h cap : loaded pm e st ->
  (forall a, (forall n k, In (n,k) (pm_temps pm) -> occupies pm n k a -> lookup n e = None) ->
    forall d, st a <> CCap d) -> st h = CCap cap ->
  ~ (forall n p, lookup n e = Some (WPtr p) -> ptr_cap p <> cap).
Proof.
  intros Load Seed Cell Missing. eapply (Seed h); [|exact Cell].
  intros n k Member At. destruct (lookup n e) as [x|] eqn:Found; [|reflexivity].
  specialize (Load n k x Member Found). exfalso. destruct At as [-> | [-> ->]].
  - destruct k; cbn [read_temp] in Load; rewrite Cell in Load; discriminate.
  - cbn [read_temp] in Load. rewrite Cell in Load.
    destruct (st (pm_home pm n)) as [[a| |]| |]; try discriminate.
    injection Load as <-. exact (Missing _ _ Found eq_refl).
Qed.

(** The caller supplies all objects at entry. The first handshake will
    choose which ones the collector must retain. *)
Theorem retained_entry w md c fr st fuel : SelectRuntime.ready w md c ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  let pm := lo_place (layout_of md) (call_function c) in
  loaded pm (fr_env fr) st ->
  (forall h, (forall n k, In (n,k) (pm_temps pm) -> occupies pm n k h -> lookup n (fr_env fr) = None) ->
    forall d, st h <> CCap d) ->
  resident w md c (mkLConfig (placed fr st) [] (call_memory c) fuel) (call_machine c).
Proof.
  intros Ready Frame pm Load Seed.
  destruct (file_ready _ _ _ Ready) as [[_ (spec & u & _ & _ & Mem & Machine & (_ & Heap & _ & Apart & _) & _)] _].
  assert (All : lowers (fun _ => True) (call_memory c) st).
  { intros h cap Cell. destruct (initial_roots _ _ _ Ready) as (_ & _ & K & ro & _ & _ & Args & _).
    assert (Has : forall b, cap = Obj b \/ cap = Ro b ->
      exists obj, object_region b (m_regions (call_memory c)) = Some obj /\ True).
    { intros b Eq. destruct (object_region b _) eqn:ObjAt; [eauto|]. exfalso.
      eapply entry_cap; [exact Load|exact Seed|exact Cell|]. intros q ptr Lookup E.
      specialize (Args ptr (bound_argument _ _ _ _ _ Frame Lookup)). rewrite E in Args.
      destruct Eq as [->| ->]; destruct Args as [obj [Found _]]; congruence. }
    destruct cap; try exact I; apply Has; auto. }
  exists (fun _ => True), (read_only u), (arrays_of (call_machine c)). split; [constructor|exact All].
  - exact (initial_history _ _ _ Ready).
  - exact (initial_generation _ _ _ Ready).
  - exact (initial_caches _ _ _ Ready).
  - intros t Map Change. cbn [lc_mem]. rewrite Mem, Machine. rewrite Machine in Map, Change. apply heap_on_all.
    eapply heap_outside; [exact Heap|exact Map|]. intros x Inside. eapply proj1. apply Change.
    intro Range. apply Inside. apply Apart. unfold reserved. lia.
  - apply (proj2 (initial_data _ _ _ Ready) _ (arrays_of (call_machine c))).
    rewrite Mem, Machine. now apply heap_on_all.
  - intros lf [<-|[]] n p Need Read. exact (lower_read _ _ _ _ _ _ All Read).
Qed.

(** ## Private writes leave the retained objects alone

    The processor reports the address range of each store. If all of
    those ranges lie in the private stack or the thread link, neither
    a heap byte nor a pending getter's cache word can change. *)

Lemma retained_heap w md c l v K ro arrays : retained_on w md c l v K ro arrays ->
  heap_on K (lc_mem l) ro arrays v.
Proof. intros H. apply (objects_at _ _ _ _ _ _ _ _ H v eq_refl). intros x _. auto. Qed.

(** A stack write or a returning helper can change bytes elsewhere.
    Each cache test reads precisely eight bytes from its own half. *)
Lemma cache_unchanged w K m ro v t : cache_state w K m ro v ->
  (forall n g flag, data_cache w n = Some (g,flag) -> forall x, address g <= x < address g + 16 ->
    bytes t x = bytes v x /\ mapped t x = mapped v x) -> cache_state w K m ro t.
Proof.
  intros Old Keep n g flag Entry a b. specialize (Keep n g flag Entry). unfold a.
  assert (Word : forall p, address g <= p -> p + 8 <= address g + 16 ->
    word_at t p = word_at v p /\ accessible S64 p t = accessible S64 p v).
  { intros p Lo Hi. split.
    - apply read_at_agree. intros i R. cbn in R. apply (proj1 (Keep (p+i) ltac:(lia))).
    - unfold accessible. apply Bool.eq_true_iff_eq. rewrite !all_mapped_spec.
      split; intros M i R; specialize (M i R); cbn in R; rewrite (proj2 (Keep (p+i) ltac:(lia))) in *; exact M. }
  destruct (Word (address g) ltac:(lia) ltac:(lia)) as [W M].
  destruct (Word (address g+8) ltac:(lia) ltac:(lia)) as [W' M'].
  rewrite M, M', W, W'. exact (Old _ _ _ Entry).
Qed.

Lemma retained_change w md c l v t K ro arrays : SelectRuntime.ready w md c ->
  retained_on w md c l v K ro arrays -> mapped t = mapped v -> private_change (call_machine c) v t ->
  retained_on w md c l t K ro arrays.
Proof.
  intros Ready [Hist Lock Apart Heap Data Demand] Map Change.
  destruct (private_stable _ _ _ Ready _ _ _ Hist Change) as [Next Eq].
  constructor; try assumption.
  - rewrite Eq. destruct Lock as (Unique & Active & Empty & Pending).
    split; [exact Unique|]. split; [exact Active|]. split; [exact Empty|].
    apply Forall_forall. intros a Member. apply Forall_forall with (x:=a) in Pending; [|exact Member].
    destruct Pending as [[M1 [M2 [B1 B2]]] Nonzero]. split; [|exact Nonzero].
    assert (Keep : forall x, address a <= x -> x + 8 <= address a + 16 -> word_at t x = word_at v x).
    { intros x Lo Hi. apply read_at_agree. intros i R. cbn in R.
      eapply proj1. apply Change. intro Range. apply (Apart a Member (x+i) ltac:(lia)). unfold reserved. lia. }
    unfold cache_pair, accessible in *. rewrite Map, !Keep by lia. auto.
  - now rewrite Eq.
  - intros u Mu Cu. apply Heap; [congruence|]. intros x Outside.
    destruct (Change x Outside), (Cu x Outside). split; congruence.
  - apply (cache_unchanged _ _ _ _ v t Data). intros n g flag Entry x Range.
    apply Change. intro Inside. apply (proj2 (proj2 (proj1 (initial_data _ _ _ Ready)) n g flag Entry x Range)).
    unfold reserved. lia.
Qed.

(** This rule covers every internal instruction, including those that
    do not write memory. The located state stays fixed during the step. *)
Theorem retained_private w md c l {rt code} (a : addresses rt code) h pc line op v act t :
  SelectRuntime.ready w md c -> retained w md c l v ->
  file_decode code line = Some op -> file_step a h pc line v = Some (act,t) -> internal_step a op v ->
  (forall p n, file_attempted a op v p n Write -> forall x, p <= x < p+n ->
    let s := call_machine c in limit s - 16 <= x < stack s \/ tls s + 16 <= x < tls s + 24) ->
  retained w md c l t.
Proof.
  intros Ready (K & ro & arrays & H) Decode Step Internal Private.
  destruct (file_step_writes a h pc line op v act t Decode Step Internal) as [Map Writes].
  exists K, ro, arrays. eapply retained_change; [exact Ready|exact H|exact Map|].
  intros x Outside. split; [|now rewrite Map]. destruct (Z.eq_dec (bytes t x) (bytes v x)) as [Eq|Ne]; [exact Eq|].
  destruct (Writes _ Ne) as (p & n & Attempt & Range). exfalso. exact (Outside (Private p n Attempt x Range)).
Qed.

(** ## What the caller observes

    Collection can change a freed pointer's lower without changing its
    address. The result still needs a header for a returned object or
    an empty singleton for a redirected pointer. The return address and
    saved registers obey the same rules as for a call without collection. *)

Definition answer_on why v o m := exists K ro arrays, heap_on K m ro arrays v /\
  match why, o with
  | Returned _, Ret (WInt x) => get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = x
  | Returned _, Ret (WPtr p) => get_reg S64 RAX v = 0 /\ get_reg S64 RDX v = ptr_addr p /\
      lower_on K m ro v (get_reg S64 RCX v) (ptr_cap p)
  | Returned _, RetVoid => get_reg S64 RAX v = 0
  | AccessFailure, Semantics.Trap reason =>
      exists cap n r al, lower_on K m ro v (get_reg S64 RSI v) cap /\
        Amd64Checks.supported_check n al /\
        access_res m (get_reg S64 RDI v) cap n r al = Some (RTrap reason)
  | _, _ => False
  end.

Definition result_on c why v o m :=
  let s := call_machine c in
  match why with
  | StackOverflow => True
  | AccessFailure => answer_on why v o m
  | Returned target => answer_on why v o m /\
      target = read_at S64 (bytes s) (stack s) /\ stack v = wrap S64 (stack s + 8) /\
      get_reg S64 RBP v = get_reg S64 RBP s /\
      (forall r, In r callee_saved_hregs -> get_reg S64 (home_register r) v = get_reg S64 (home_register r) s) /\
      read_at S64 (bytes v) (tls s + 16) = read_at S64 (bytes s) (tls s + 16)
  end.

(** A leaf that preserves every object can choose the entire heap. *)
Lemma answer_full why v o m : SelectRep.result why v o m -> answer_on why v o m.
Proof.
  intros (ro & arrays & Heap & Ans). exists (fun _ => True), ro, arrays.
  split; [now apply heap_on_all|]. destruct why, o; try contradiction; try assumption.
  - destruct x; try contradiction; try assumption. destruct Ans as [Zero [Addr Root]].
    split; [exact Zero|]. split; [exact Addr|]. left. auto.
  - destruct Ans as (cap & n & r & al & Root & Check & Trap).
    exists cap, n, r, al. split; [left; auto | auto].
Qed.

Theorem result_full c why v o m : FileCall.result c why v o m -> result_on c why v o m.
Proof.
  destruct why; simpl; [intros [Ans Rest]; split; [now apply answer_full|exact Rest]|apply answer_full|auto].
Qed.
