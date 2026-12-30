(** The collector reads the number of ordinary slots from a loaded
    frame description. We compare that count with the compiler's
    plan before we use a slot to retain a live pointer. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64AuditWorld Amd64Survives Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso
  SelectRep SelectStack SelectRuntime SelectRetained SelectTrace SelectDriver.
From Backend Require SelectCold SelectRoots SelectSuspended.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** Sharing a pointer argument changes which names use the same
    slot but leaves all three counts in the description unchanged. *)
Lemma loaded_index f pl s info i :
  origin_counts s info (if setjmp_func f then pl else share_param_lowers f pl) ->
  0 <= i < SelectRoots.count (entry_plan f pl) -> ordinary s info i.
Proof.
  intros [Total [Sites Locals]]. unfold ordinary. rewrite Total,Sites,Locals.
  unfold SelectRoots.count,entry_plan,share_param_lowers. destruct (setjmp_func f), (shared_flights f); trivial.
Qed.

Lemma traced_word w md rt c l v origin K ro arrays fr n p pl rc d :
  let f := lf_fn fr in let sy := Abi.module_symbols md in
  ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  root_word md rt v origin fr n p ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  pm_lower (lo_place (layout_of md) f) n = HSlot d ->
  traced_slot w v origin (word_at v (p + cx_base (rc_cx rc) - d)).
Proof.
  intros f sy Ready Honest Kept (pl' & rc' & o & which & i & s & off & Fn & Plan & Ctx & Link & Kind & Symbol &
    Base & Slot & Eq & Range & Access & _) Lower Context At.
  fold f sy in Plan,Ctx,Slot. rewrite Lower in Plan. injection Plan as <-. rewrite Context in Ctx. injection Ctx as <-.
  change (pm_lower (function_placement sy f) n = HSlot d) in At. rewrite At in Slot. injection Slot as <-.
  destruct (proj1 (initial_origins _ _ _ Ready) _ Fn which ltac:(simpl in Kind |- *; tauto)) as (addr & info & Entry & Counts).
  destruct (linked_origins _ _ Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (proj1 (proj2 (initial_origins _ _ _ Ready)) _ _ Listed) as [Nonzero Value].
  rewrite <- Value in Listed. specialize (Counts _ Lower). rewrite <- Value in Counts.
  pose proof (metadata_at _ _ _ _ _ _ _ _ Kept) as Meta.
  destruct (SelectCold.slot_counts _ _ _ _ _ Meta Listed (loaded_index _ _ _ _ _ Counts Range)) as [Same Index].
  rewrite <- Same in Listed. exists p,o. split; [exact Link|]. split; [exact Nonzero|]. split; [exact Listed|].
  exists i. split; [exact Index|]. split; [exact Access|]. f_equal. unfold frame_link,at_slot in *. lia.
Qed.

(** Each suspended call has its own frame, even when two calls
    resume at the same instruction. We advance both lists together
    so that each caller keeps its own base pointer. *)
Lemma waiting_slots w md rt c l v origin K ro arrays cs ls :
  let m := lc_mem l in let small := fun b => K b /\ traced w K v origin m b in
  ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  Forall2 (waiting w md K m ro v) cs ls ->
  (forall k fr n, nth_error (map fst cs) k = Some fr -> In (n,P) (function_temps (lf_fn fr)) ->
    needed (lf_fn fr) (lf_at fr) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin fr n p) ->
  Forall2 (waiting w md small m ro v) cs ls.
Proof.
  intros m small Ready H Kept All. induction All as [|caller p cs ls Wait _ IH]; intro Words; [constructor|].
  constructor.
  - intros pl rc Plan Ctx. apply SelectRoots.traced_demands; [exact (Wait pl rc Plan Ctx)|].
    intros n d Class Need _ Slot. destruct (Words O _ n eq_refl Class Need) as (q & Position & Root).
    injection Position as <-. exact (traced_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready H Kept Root Plan Ctx Slot).
  - apply IH. intros k. exact (Words (S k)).
Qed.

(** A deeper call preserves both the address of the caller's array and
    the count at that address. The same index still names the element. *)
Lemma numbered_array w md c v a o i j : let s := call_machine c in
  ready w md c -> surviving s v -> metadata_kept w s v ->
  linked_frame s (saved_origin s) a o -> listed w o (word_at s o) ->
  aux_index s (word_at s o) i -> word_at s (a+16+8*i) <> 0 ->
  0 <= j < word_at s (word_at s (a+16+8*i)) ->
  listed w o (word_at v o) /\ aux_index v (word_at v o) i /\
  valid_aux v 0 a (word_at v o) (a+16+8*i) /\
  word_at v (a+16+8*i) = word_at s (a+16+8*i) /\
  0 <= j < word_at v (word_at s (a+16+8*i)).
Proof.
  intros s Ready Old Meta Link List I NZ J.
  destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & _ & _ &
    (_ & (k & _ & _ & _ & (_ & _ & _ & Rows & _) & _) & _) & _)] _].
  pose proof (proj1 (proj2 (Rows _ _ Link) i I)) as Valid. fold s in Valid.
  assert (Keep : forall q, aux_locations s (a+16+8*i) q -> same_word s v q).
  { intros q Q. apply (proj2 (proj2 (Old _ _ Link))). exists i. auto. }
  destruct (SelectMapKeep.counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  rewrite Eq. split; [exact List|]. split.
  - unfold aux_index. now rewrite (proj1 (Counts 16 ltac:(auto))),
      (proj1 (Counts 36 ltac:(auto))), (proj1 (Counts 40 ltac:(auto))).
  - split.
    + refine (proj1 (SelectAuxKeep.array_kept s v 0 a (word_at s o) _
        (proj1 (Counts 16 ltac:(auto))) _ Keep)).
      destruct Valid as [Read [Zero|[_ [Size Rest]]]]; [contradiction|].
      split; [exact Read|]. right. split; [left; exact (proj1 Size)|auto].
    + split; [exact (proj1 (Keep _ (or_introl eq_refl)))|].
      now rewrite (proj1 (Keep _ (or_intror (conj NZ (or_introl eq_refl))))).
Qed.

(** The original caller registers an ordinary slot by index and an
    array element by the indices of both its slot and its element. *)
Lemma numbered_trace w md c l v K ro arrays ls origin : let s := call_machine c in
  ready w md c -> retained_on w md c l v K ro arrays ->
  top v <> 0 -> linked_prefix v (top s) (word_at v (top v)) ls ->
  forall p cap, roots (registered_frame w) p cap -> word_at v p <> 0 ->
    traced_slot w v origin (word_at v p) \/ aux_target w v origin (word_at v p).
Proof.
  intros s Ready State Top Prefix p cap Root NZ.
  destruct (registered_entry _ _ _ Ready) as (_ & _ & _ & Number & _).
  destruct (outside_at _ _ _ _ _ _ _ _ State) as [Same _ _ Older].
  destruct (Number p cap Root) as (Span & Access & Find).
  assert (Word : word_at v p = word_at s p).
  { apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same,Span. lia. }
  fold s in Find. destruct (Find ltac:(congruence)) as
    [(a & o & i & Link & Listed & Index & Eq)|(a & o & i & j & Link & Listed & I & Nonzero & J & At)].
  2: { right. destruct (numbered_array w md c v a o i j Ready Older
         (metadata_at _ _ _ _ _ _ _ _ State) Link Listed I Nonzero J) as (List & Idx & Valid & Eq & Range).
       exists a,o. split; [exact (surviving_chain _ _ _ origin _ Older Top Prefix _ _ Link)|].
       split; [exact (proj1 (proj1 (proj2 (initial_origins _ _ _ Ready)) _ _ Listed))|].
       split; [exact List|]. exists i. split; [exact Idx|]. split; [exact Valid|].
       cbn zeta. rewrite Eq. split; [exact Nonzero|]. exists j. rewrite At in NZ |- *; auto. }
  left.
  pose proof (proj1 (proj2 (initial_origins _ _ _ Ready)) _ _ Listed) as [Nonzero Value].
  destruct (SelectCold.slot_counts _ _ _ _ _ (metadata_at _ _ _ _ _ _ _ _ State) Listed Index) as [Info Now].
  exists a,o. split; [exact (surviving_chain _ _ _ origin _ Older Top Prefix _ _ Link)|].
  split; [exact Nonzero|]. split; [now rewrite Info|]. exists i. split; [exact Now|].
  rewrite <- Eq. split; [|reflexivity]. apply all_mapped_spec. intros j J.
  rewrite (proj2 (Same _ (Span (p+j) ltac:(change (0 <= j < 8) in J; lia)))).
  exact (proj1 (all_mapped_spec _ _ _) Access j J).
Qed.

(** A store can call two helpers before the IR takes a step. The
    first helper can overwrite scratch registers. We still trace the
    pointer slots for the values the IR had before either call. *)
Theorem collect_frame w md rt c l s v ls origin which pl rc K ro arrays original :
  let lf := lc_frame l in let f := lf_fn lf in let sy := Abi.module_symbols md in
  let m := lc_mem l in let small := fun b => K b /\ traced w K v origin m b in
  validated md -> plain_module md -> no_dropped_reads md -> ready w md c -> honest w rt -> backed c v ->
  chain md (call_machine c) (lc_callers l) s v ls -> Forall2 (SelectSuspended.caller md rt v) (lc_callers l) ls ->
  limit (call_machine c) - 16 <= stack v <= stack s -> tls v = tls s -> top v <> 0 ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body (function_placement sy f) rc s (lf_store lf) v ->
  In which ["n";"c"] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  retained_on w md c l v K ro arrays -> demands w md K m ro v (with_store lf original) (get_reg S64 RBP v) [] ->
  Forall2 (waiting w md K m ro v) (lc_callers l) ls ->
  retained_on w md c l v small ro arrays /\ rooted w small v origin m /\
  demands w md small m ro v (with_store lf original) (get_reg S64 RBP v) [] /\ Forall2 (waiting w md small m ro v) (lc_callers l) ls.
Proof.
  intros lf f sy m small Valid Plain Reads Ready Honest Map Chain All Range Thread Head Fn Plan Ctx Framed Body Kind Symbol Kept Active Suspended.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain Frame) as Prefix.
  rewrite Framed in Prefix.
  assert (Eq : top v = top_link s v) by (change (top_link v v = top_link s v); unfold top_link; now rewrite Thread).
  rewrite <- Eq in Prefix.
  destruct (collecting _ _ _ _ _ _ _ _ origin Kept
    (numbered_trace _ _ _ _ _ _ _ _ _ _ Ready Kept Head Prefix)
    (pin_at_cut _ _ _ _ _ _ _ _ _ _ Ready Kept Head Prefix)) as [Retained Roots].
  split; [exact Retained|]. split; [exact Roots|]. split.
  - apply SelectRoots.traced_demands; [exact Active|]. intros n d Class Need _ Slot.
    pose proof (active_word w md rt c l s v ls origin pl rc which n d Valid Ready Map Chain Range Thread Head Fn Plan Ctx Framed Body Kind Symbol Class Slot) as Root.
    pose proof (traced_word _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Honest Kept Root Plan Ctx Slot) as Trace.
    assert (Top : top v = frame_link rc s).
    { change (top_link v v = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s v).
      now rewrite (frame_top _ _ _ Frame),Framed. }
    replace (get_reg S64 RBP v) with (top v + cx_base (rc_cx rc)); [exact Trace|].
    rewrite Top,(proj1 Frame). unfold frame_link,at_slot. lia.
  - eapply waiting_slots; [exact Ready|exact Honest|exact Kept|exact Suspended|].
    apply (suspended_word w md rt c _ _ _ _ origin Valid Plain Reads Ready Map Chain All); [unfold stack_slack; lia|].
    exact (older_frames _ _ _ _ _ _ _ _ Chain Frame Framed Thread Head).
Qed.
