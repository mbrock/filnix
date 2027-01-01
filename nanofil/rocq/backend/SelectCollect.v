(** The collector reads the number of ordinary slots from a loaded
    frame description. We compare that count with the compiler's
    plan before we use a slot to retain a live pointer. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import SelectFootprint Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64AuditWorld Amd64Survives Amd64StaticUsesLines Located LocatedAllocation LocatedNeed Gimso
  SelectRep SelectStack SelectRuntime SelectRetained SelectTrace SelectDriver.
From Backend Require SelectCold SelectRoots SelectSuspended.
From Backend Require Import SelectMap SelectAuxRow SelectMapOrigin.
From Backend Require SelectLocalTrace SelectLocalInit.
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

Lemma traced_word_by w md rt c l v origin (K : tracked) ro arrays fr n p pl rc d :
  let f := lf_fn fr in let sy := Abi.module_symbols md in
  preservation w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  root_word md rt v origin fr n p ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  pm_lower (lo_place (layout_of md) f) n = HSlot d ->
  traced_slot w v origin (word_at v (p + cx_base (rc_cx rc) - d)).
Proof.
  intros f sy Ready Honest Kept (pl' & rc' & o & which & i & s & off & Fn & Plan & Ctx & Link & Kind & Symbol &
    Base & Slot & Eq & Range & Access & _) Lower Context At.
  fold f sy in Plan,Ctx,Slot. rewrite Lower in Plan. injection Plan as <-. rewrite Context in Ctx. injection Ctx as <-.
  change (pm_lower (function_placement sy f) n = HSlot d) in At. rewrite At in Slot. injection Slot as <-.
  destruct (proj1 (entry_origins _ _ _ Ready) _ Fn which ltac:(simpl in Kind |- *; tauto)) as (addr & info & Entry & Counts).
  destruct (linked_origins _ _ Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (proj1 (proj2 (entry_origins _ _ _ Ready)) _ _ Listed) as [Nonzero Value].
  rewrite <- Value in Listed. specialize (Counts _ Lower). rewrite <- Value in Counts.
  pose proof (metadata_at _ _ _ _ _ _ _ _ Kept) as Meta.
  destruct (SelectCold.slot_counts _ _ _ _ _ Meta Listed (loaded_index _ _ _ _ _ Counts Range)) as [Same Index].
  rewrite <- Same in Listed. exists p,o. split; [exact Link|]. split; [exact Nonzero|]. split; [exact Listed|].
  exists i. split; [exact Index|]. split; [exact Access|]. f_equal. unfold frame_link,at_slot in *. lia.
Qed.

(** Each suspended call has its own frame, even when two calls
    resume at the same instruction. We advance both lists together
    so that each caller keeps its own base pointer. *)
Lemma waiting_slots_by w md rt c l v origin (K : tracked) ro arrays cs ls :
  let m := lc_mem l in let small := scanned w K v origin m in
  preservation w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  Forall2 (waiting w md K m ro v) cs ls ->
  (forall k fr n, nth_error (map fst cs) k = Some fr -> In (n,P) (function_temps (lf_fn fr)) ->
    needed (lf_fn fr) (lf_at fr) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin fr n p) ->
  Forall2 (waiting w md small m ro v) cs ls.
Proof.
  intros m small Ready H Kept All. induction All as [|caller p cs ls Wait _ IH]; intro Words; [constructor|].
  constructor.
  - intros pl rc Plan Ctx. apply SelectRoots.traced_demands; [exact (Wait pl rc Plan Ctx)|].
    intros n d Class Need _ Slot. destruct (Words O _ n eq_refl Class Need) as (q & Position & Root).
    injection Position as <-. exact (traced_word_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready H Kept Root Plan Ctx Slot).
  - apply IH. intros k. exact (Words (S k)).
Qed.

(** Each saved frame names its own array. We follow the machine link
    and the IR caller together, even when two calls run the same code. *)
Lemma waiting_locals_by w md rt c inner l v origin (K : tracked) ro arrays cs s ls (keep : tracked) :
  let m := lc_mem l in let small := scanned w K v origin m in
  validated md -> preservation w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  chain md (call_machine inner) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  waiting_all w md K m ro v cs ls -> Forall2 (waiting w md small m ro v) cs ls ->
  (forall p, In p ls -> linked_frame v origin p (word_at v (p+8)) /\
    array_row w (call_machine c) K m v p (word_at v (p+8))) ->
  (forall d, small d -> keep d) -> (forall k i, handles small k i -> handles keep k i) -> (forall d, keep d -> K d) -> waiting_all w md keep m ro v cs ls.
Proof.
  intros m small Valid Ready H Heap Chain. unfold small in *. clear small.
  induction Chain as [v|lf pd cs parent before u pc v ls pl rc sy f Chain IH Plan Ctx Body Range Order]; [auto|].
  intros Callers All Temps Rows Grow Handles Sub.
  remember (if rc_framed rc then frame_link rc parent :: ls else ls) as nodes eqn:Eq.
  destruct nodes as [|p tail]; inversion Callers as [|? ? ? ? Caller Rest]; subst.
  destruct Caller as (Fn & _ & Framed & which & Kind & Symbol).
  rewrite (Framed pl rc Plan Ctx) in Eq. injection Eq as -> ->.
  inversion Temps as [|? ? ? ? Head More]; subst.
  destruct All as [[_ [Done Cases]] Older]. split; [|apply IH; auto; intros; apply Rows; now right].
  split; [|split; [exact Done|]].
  { intros q r P C n ptr Class Need Skip Read d Slot. eapply home_change;
      [exact (Head q r P C n ptr Class Need Skip Read d Slot)|reflexivity|auto|exact Handles|auto|intros; now split]. }
  intro Ne.
  destruct (Cases Ne) as (Once & Unique & Out & Lo & Hi & Layout).
  split; [exact Once|]. split; [exact Unique|]. split; [intros x n b X B New; exact (Out x n b X B (Sub b New))|].
  split; [exact Lo|]. split; [exact Hi|]. intros q r P C. cbn zeta. intros x n Member.
  cbn [fst] in P,C. unfold sy,f in *. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  destruct (Layout pl rc Plan Ctx x n Member) as [Test Case]. split; [exact Test|].
  destruct (existsb _ _); [exact Case|]. destruct Case as (b & obj & root & At & Installed & Store & Homes).
  exists b,obj,root. split; [exact At|]. split; [exact Installed|]. split; [exact Store|].
  intros j J. eapply (home_change w (scanned w K v origin (lc_mem l)) keep (lc_mem l) (lc_mem l) ro ro v v); [|reflexivity|intros; split; [apply Grow; eassumption|reflexivity]|exact Handles|auto|intros; now split]. apply (SelectLocalTrace.retain_target _ _ _ _ _ _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Heap) (Homes j J)).
  destruct (Rows _ (or_introl eq_refl)) as [Link Row].
  pose proof (loaded_origin_by _ _ _ _ _ _ _ _ _ Ready (linked_origins _ _ H) (metadata_at _ _ _ _ _ _ _ _ Heap) Fn Plan Kind Symbol) as Loaded.
  assert (Low : 0 <= frame_link rc parent).
  { clear -Link. unfold linked_frame in Link. induction Link; apply (proj1 (read_at_range S64 _ _)). }
  replace (frame_link rc parent + cx_base (rc_cx rc)) with (stack parent-8) in * by (unfold frame_link,at_slot; lia).
  refine (SelectLocalTrace.local_target _ _ _ _ _ _ parent _ _ _ _ _ _ _ _ _ _ j Valid Fn Plan Ctx Member Store eq_refl eq_refl Link Loaded Row ltac:(lia) Low _ _ J).
  all: destruct Installed as (_ & _ & _ & _ & _ & o & d & Obj & _ & Slot & Ptr & Size & _);
    unfold SelectLocalInit.storage in Store; rewrite Obj,Slot in Store; injection Store as <- <-; assumption.
Qed.

(** A deeper call preserves both the address of the caller's array and
    the count at that address. The same index still names the element. *)
Lemma numbered_array_by w md c v a o i j : let s := call_machine c in
  preservation w md c -> surviving s v -> metadata_kept w s v ->
  linked_frame s (saved_origin s) a o -> listed w o (word_at s o) ->
  aux_index s (word_at s o) i -> word_at s (a+16+8*i) <> 0 ->
  0 <= j < word_at s (word_at s (a+16+8*i)) ->
  listed w o (word_at v o) /\ aux_index v (word_at v o) i /\
  valid_aux v 0 a (word_at v o) (a+16+8*i) /\
  word_at v (a+16+8*i) = word_at s (a+16+8*i) /\
  0 <= j < word_at v (word_at s (a+16+8*i)).
Proof.
  intros s Ready Old Meta Link List I NZ J.
  destruct (entry_frames _ _ _ Ready) as [k (_ & _ & _ & Rows & _)].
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
Lemma numbered_trace_by w md c l v K ro arrays ls origin : let s := call_machine c in
  preservation w md c -> retained_on w md c l v K ro arrays ->
  top v <> 0 -> linked_prefix v (top s) (word_at v (top v)) ls ->
  forall p cap, roots (registered_frame w) p cap -> word_at v p <> 0 ->
    traced_slot w v origin (word_at v p) \/ aux_target w v origin (word_at v p).
Proof.
  intros s Ready State Top Prefix p cap Root NZ.
  pose proof (entry_slots _ _ _ Ready) as Number.
  destruct (outside_at _ _ _ _ _ _ _ _ State) as [Same _ _ Older].
  destruct (Number p cap Root) as (Span & Access & Find).
  assert (Word : word_at v p = word_at s p).
  { apply read_at_agree. intros i I. change (0 <= i < 8) in I. apply Same,Span. lia. }
  fold s in Find. destruct (Find ltac:(congruence)) as
    [(a & o & i & Link & Listed & Index & Eq)|(a & o & i & j & Link & Listed & I & Nonzero & J & At)].
  2: { right. destruct (numbered_array_by w md c v a o i j Ready Older
         (metadata_at _ _ _ _ _ _ _ _ State) Link Listed I Nonzero J) as (List & Idx & Valid & Eq & Range).
       exists a,o. split; [exact (surviving_chain _ _ _ origin _ Older Top Prefix _ _ Link)|].
       split; [exact (proj1 (proj1 (proj2 (entry_origins _ _ _ Ready)) _ _ Listed))|].
       split; [exact List|]. exists i. split; [exact Idx|]. split; [exact Valid|].
       cbn zeta. rewrite Eq. split; [exact Nonzero|]. exists j. rewrite At in NZ |- *; auto. }
  left.
  pose proof (proj1 (proj2 (entry_origins _ _ _ Ready)) _ _ Listed) as [Nonzero Value].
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
Theorem collect_frame_by w md rt c inner l s v ls origin which pl rc (K : tracked) ro arrays original :
  let lf := lc_frame l in let f := lf_fn lf in let sy := Abi.module_symbols md in
  let m := lc_mem l in let small := scanned w K v origin m in
  validated md -> plain_module md -> no_dropped_reads md -> preservation w md c -> honest w rt ->
  (forall i, pins (registered_frame w) i -> frozen (private (registered_frame w)) (call_machine c) (addr i)) ->
  (forall k i, handle_pins (registered_frame w) k i -> frozen (private (registered_frame w)) (call_machine c) (addr i)) ->
  (forall p, limit (call_machine inner) - stack_slack <= p -> p <= stack (call_machine inner) -> accessible S64 p v = true) ->
  tls (call_machine inner) = tls (call_machine c) -> top (call_machine inner) = top (call_machine c) ->
  chain md (call_machine inner) (lc_callers l) s v ls -> Forall2 (SelectSuspended.caller md rt v) (lc_callers l) ls ->
  limit (call_machine inner) - 16 <= stack v <= stack s -> tls v = tls s -> top v <> 0 ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body (function_placement sy f) rc s (lf_store lf) v ->
  In which ["n";"c"] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  retained_on w md c l v K ro arrays -> demands w md K m ro v (with_store lf original) (get_reg S64 RBP v) [] ->
  (let h := top_link (call_machine c) v in mapped_aux w (call_machine c) K m v h (word_at v (h+8))) -> waiting_all w md K m ro v (lc_callers l) ls ->
  retained_on w md c l v small ro arrays /\ rooted w small v origin m /\
  demands w md small m ro v (with_store lf original) (get_reg S64 RBP v) [] /\ waiting_all w md small m ro v (lc_callers l) ls.
Proof.
  intros lf f sy m small Valid Plain Reads Ready Honest Pins Handles Map TLS Saved Chain All Range Thread Head Fn Plan Ctx Framed Body Kind Symbol Kept Active Scanned Suspended.
  pose proof (body_frame _ _ _ _ _ Body) as Frame.
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain Frame) as Prefix.
  rewrite Framed in Prefix.
  assert (Eq : top v = top_link s v) by (change (top_link v v = top_link s v); unfold top_link; now rewrite Thread).
  change (top_link (call_machine inner) (call_machine inner) = top (call_machine c)) in Saved.
  rewrite <- Eq,Saved in Prefix.
  assert (Pinned : forall i, pins (registered_frame w) i -> traced w K v origin m i).
  { intros i P. destruct (entry_frames _ _ _ Ready) as [B Roots].
    destruct (outside_at _ _ _ _ _ _ _ _ Kept) as [Bytes _ _ Links Held].
    destruct (Held i P) as [Ki [obj F]].
    pose proof (Amd64Checks.lower_range _ _ _ _ (SelectFootprint.headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Kept) _ _ Ki F)).
    exact (proj1 (frozen_trace _ _ _ _ _ K m origin _ i Roots (metadata_at _ _ _ _ _ _ _ _ Kept) Links Bytes
      (surviving_chain _ _ _ _ _ Links Head Prefix) (Pins i P)) ltac:(lia)). }
  assert (Marked : forall k i, handle_pins (registered_frame w) k i -> marked w K v origin m k i).
  { intros k i P. destruct (entry_frames _ _ _ Ready) as [B Roots].
    destruct (outside_at _ _ _ _ _ _ _ _ Kept) as [Bytes _ _ Links _ _ Held].
    destruct (special_headers _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Kept) k i (Held k i P)) as [[RangeH _] _].
    destruct (proj1 (frozen_source _ _ _ _ _ origin _ i Roots (metadata_at _ _ _ _ _ _ _ _ Kept) Links Bytes
      (surviving_chain _ _ _ _ _ Links Head Prefix) (Handles k i P)) ltac:(lia)) as [Slot|Array]; [now left|right; now left]. }
  destruct (collecting _ _ _ _ _ _ _ _ origin Kept
    (numbered_trace_by _ _ _ _ _ _ _ _ _ _ Ready Kept Head Prefix) Pinned Marked) as [Retained Roots].
  split; [exact Retained|]. split; [exact Roots|]. split.
  - apply SelectRoots.traced_demands; [exact Active|]. intros n d Class Need _ Slot.
    pose proof (active_word_by md rt inner l s v ls origin pl rc which n d Valid Map Chain Range Thread Head Fn Plan Ctx Framed Body Kind Symbol Class Slot) as Root.
    pose proof (traced_word_by _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Honest Kept Root Plan Ctx Slot) as Trace.
    assert (Top : top v = frame_link rc s).
    { change (top_link v v = frame_link rc s). unfold top_link. rewrite Thread. fold (top_link s v).
      now rewrite (frame_top _ _ _ Frame),Framed. }
    replace (get_reg S64 RBP v) with (top v + cx_base (rc_cx rc)); [exact Trace|].
    rewrite Top,(proj1 Frame). unfold frame_link,at_slot. lia.
  - eapply waiting_locals_by; [exact Valid|exact Ready|exact Honest|exact Kept|exact Chain|exact All|exact Suspended| | |exact (fun _ X => X)|exact (fun _ _ X => X)|exact (fun _ X => proj1 X)].
    + eapply waiting_slots_by; [exact Ready|exact Honest|exact Kept|exact (waiting_all_temps _ _ _ _ _ _ _ _ Suspended)|].
      apply (suspended_word_by md rt inner _ _ _ _ origin Valid Plain Reads Map Chain All); [unfold stack_slack; lia|].
      exact (older_frames _ _ _ _ _ _ _ _ Chain Frame Framed Thread Head).
    + intros p Member. split; [exact (older_frames _ _ _ _ _ _ _ _ Chain Frame Framed Thread Head p Member)|].
      cbn zeta in Scanned. rename Scanned into Rows.
      replace (top_link (call_machine c) v) with (top v) in Rows by
        (change (top_link v v = top_link (call_machine c) v); unfold top_link; rewrite Thread,(proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))),TLS; reflexivity).
      apply (proj1 (mapped_rows _ _ _ _ _ _ _) Rows). exact (older_frames _ _ _ _ _ _ _ _ Chain Frame Framed Thread Head p Member).
Qed.

Lemma traced_word w md rt c l v origin (K : tracked) ro arrays fr n p pl rc d :
  let f := lf_fn fr in let sy := Abi.module_symbols md in
  ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  root_word md rt v origin fr n p ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  pm_lower (lo_place (layout_of md) f) n = HSlot d ->
  traced_slot w v origin (word_at v (p + cx_base (rc_cx rc) - d)).
Proof.
  intros f sy Ready. exact (traced_word_by w md rt c l v origin K ro arrays fr n p pl rc d (fixed_preservation _ _ _ Ready)).
Qed.

Lemma waiting_slots w md rt c l v origin (K : tracked) ro arrays cs ls :
  let m := lc_mem l in let small := scanned w K v origin m in
  ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  Forall2 (waiting w md K m ro v) cs ls ->
  (forall k fr n, nth_error (map fst cs) k = Some fr -> In (n,P) (function_temps (lf_fn fr)) ->
    needed (lf_fn fr) (lf_at fr) n -> exists p, nth_error ls k = Some p /\ root_word md rt v origin fr n p) ->
  Forall2 (waiting w md small m ro v) cs ls.
Proof.
  intros m small Ready. exact (waiting_slots_by w md rt c l v origin K ro arrays cs ls (fixed_preservation _ _ _ Ready)).
Qed.

Lemma waiting_locals w md rt c l v origin (K : tracked) ro arrays cs s ls (keep : tracked) :
  let m := lc_mem l in let small := scanned w K v origin m in
  validated md -> ready w md c -> honest w rt -> retained_on w md c l v K ro arrays ->
  chain md (call_machine c) cs s v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  waiting_all w md K m ro v cs ls -> Forall2 (waiting w md small m ro v) cs ls ->
  (forall p, In p ls -> linked_frame v origin p (word_at v (p+8)) /\
    array_row w (call_machine c) K m v p (word_at v (p+8))) ->
  (forall d, small d -> keep d) -> (forall k i, handles small k i -> handles keep k i) -> (forall d, keep d -> K d) -> waiting_all w md keep m ro v cs ls.
Proof.
  intros m small Valid Ready. exact (waiting_locals_by w md rt c c l v origin K ro arrays cs s ls keep Valid (fixed_preservation _ _ _ Ready)).
Qed.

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
  intros s Ready. exact (numbered_array_by w md c v a o i j (fixed_preservation _ _ _ Ready)).
Qed.

Lemma numbered_trace w md c l v K ro arrays ls origin : let s := call_machine c in
  ready w md c -> retained_on w md c l v K ro arrays ->
  top v <> 0 -> linked_prefix v (top s) (word_at v (top v)) ls ->
  forall p cap, roots (registered_frame w) p cap -> word_at v p <> 0 ->
    traced_slot w v origin (word_at v p) \/ aux_target w v origin (word_at v p).
Proof.
  intros s Ready. exact (numbered_trace_by w md c l v K ro arrays ls origin (fixed_preservation _ _ _ Ready)).
Qed.

Theorem collect_frame w md rt c l s v ls origin which pl rc (K : tracked) ro arrays original :
  let lf := lc_frame l in let f := lf_fn lf in let sy := Abi.module_symbols md in
  let m := lc_mem l in let small := scanned w K v origin m in
  validated md -> plain_module md -> no_dropped_reads md -> ready w md c -> honest w rt -> backed c v ->
  chain md (call_machine c) (lc_callers l) s v ls -> Forall2 (SelectSuspended.caller md rt v) (lc_callers l) ls ->
  limit (call_machine c) - 16 <= stack v <= stack s -> tls v = tls s -> top v <> 0 ->
  In (IFunc f) md -> Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  rc_framed rc = true -> body (function_placement sy f) rc s (lf_store lf) v ->
  In which ["n";"c"] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some origin ->
  retained_on w md c l v K ro arrays -> demands w md K m ro v (with_store lf original) (get_reg S64 RBP v) [] ->
  (let h := top_link (call_machine c) v in mapped_aux w (call_machine c) K m v h (word_at v (h+8))) -> waiting_all w md K m ro v (lc_callers l) ls ->
  retained_on w md c l v small ro arrays /\ rooted w small v origin m /\
  demands w md small m ro v (with_store lf original) (get_reg S64 RBP v) [] /\ waiting_all w md small m ro v (lc_callers l) ls.
Proof.
  intros lf f sy m small Valid Plain Reads Ready Honest Map.
  destruct (registered_entry _ _ _ Ready) as (first & _ & _ & _ & _ & _ & Pins & Handles & _).
  exact (collect_frame_by w md rt c c l s v ls origin which pl rc K ro arrays original Valid Plain Reads
    (fixed_preservation _ _ _ Ready) Honest (fun i P => proj1 (Pins i P)) (fun k i P => proj1 (Handles k i P))
    (fun p => stack_word w md c v p Ready Map) eq_refl eq_refl).
Qed.
