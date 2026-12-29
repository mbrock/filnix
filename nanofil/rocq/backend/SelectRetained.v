(** A collector can reclaim an object even though the IR remembers its
    address. At each instruction boundary we keep a set of objects that
    includes every pointer the active frame or a suspended caller still
    needs. At a [[poll]], the proof must also show how the collector can
    find these objects from the frame links. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Dominance.
From Backend Require SelectWire SelectInstall SelectForwardWindow.
From Nanofil Require Single.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64NativeHeap Amd64StaticUsesLines Amd64AuditWorld
  Amd64AuditInterface Amd64Aux Amd64Published Amd64File Amd64Procedure Amd64AllocatedHome Located LocatedAllocation
  LocatedNeed Gimso SelectHeap SelectRep SelectStack SelectFootprint SelectRuntime SelectDriver SelectFunctionRoot.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The objects a frame can still use

    What must the collector keep when a function calls the runtime?
    The function can still use some pointers when it resumes. Other
    pointers have already given up their stack slots to new values. *)

Lemma home_evidence w K m ro v lw cap : home_lower w K m ro v lw cap ->
  lower_on K m ro v lw cap /\ (forall b, cap = object_cap b (ro b) -> lw <> b -> lw = singleton w).
Proof.
  intros [Data|(n & -> & Pin & H)].
  2: { split; [right; now exists n|]. intros b E. destruct (ro b); discriminate. }
  split; [left|]; destruct Data as [Direct|(b & obj & Found & Life & End & Cap & Ne & Name & Header)].
  - now left.
  - right. exists b,obj. auto 8.
  - destruct Direct as [[|d r R] _]; intros b E Diff;
      unfold object_cap in E; repeat match type of E with context [if ?p then _ else _] => destruct p end; congruence.
  - auto.
Qed.

Lemma metadata_word w v t b : metadata_kept w v t -> (forall x, b-16 <= x < b -> metadata w x) ->
  forall z x, b-16 <= x -> x + Z.of_nat (size_bytes z) <= b ->
    read_at z (bytes t) x = read_at z (bytes v) x /\ accessible z x t = accessible z x v.
Proof.
  intros Same Meta z x Low High.
  assert (M : forall i, 0 <= i < Z.of_nat (size_bytes z) -> metadata w (x+i)) by (intros; apply Meta; lia).
  split.
  - apply read_at_agree. intros i Range. exact (proj1 (Same _ (M i Range))).
  - unfold accessible. apply Bool.eq_true_iff_eq. rewrite !all_mapped_spec.
    split; intros A i R; specialize (A i R); rewrite (proj2 (Same _ (M i R))) in *; exact A.
Qed.

Lemma keep_function w v t n b : metadata_kept w v t -> function_lower w n = Some b ->
  function_header v b -> function_header t b.
Proof.
  intros Same Pin Header.
  pose proof (metadata_word _ _ _ b Same ltac:(intros; right; right; now exists n,b)) as Word.
  destruct (Word S64 (b-16) ltac:(lia) ltac:(cbn; lia)) as [U A].
  destruct (Word S64 (b-8) ltac:(lia) ltac:(cbn; lia)) as [W B].
  unfold function_header. now rewrite U,A,W,B.
Qed.

Lemma keep_singleton w v t : metadata_kept w v t -> singleton_at v (singleton w) -> singleton_at t (singleton w).
Proof.
  intros Same [Header [Access Flags]]. set (b := singleton w) in *.
  pose proof (metadata_word _ _ _ b Same ltac:(intros; now left)) as Word.
  destruct (Word S64 (b-16) ltac:(lia) ltac:(cbn; lia)) as [U A].
  destruct (Word S64 (b-8) ltac:(lia) ltac:(cbn; lia)) as [W B].
  destruct (Word S8 (b-2) ltac:(lia) ltac:(cbn; lia)) as [F C].
  split; [|now rewrite W,B]. destruct Header. constructor; try assumption;
    unfold accessible in *; cbn [bytes mapped set_reg] in *; congruence.
Qed.

Lemma home_change w K (K' : Z -> Prop) m m' ro ro' v t lw cap :
  home_lower w K m ro v lw cap -> m_regions m' = m_regions m ->
  (forall b, K b -> K' b /\ ro' b = ro b) ->
  (forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Freed -> ro' b = ro b) ->
  metadata_kept w v t -> home_lower w K' m' ro' t lw cap.
Proof.
  intros [Data|(n & -> & Pin & Header)] Regions More Dead Same.
  2: { right. exists n. split; [reflexivity|]. split; [exact Pin|eapply keep_function; eassumption]. }
  left. destruct Data as [([|d r R] & Keep)|(b & obj & Found & Life & End & Cap & Ne & Name & Header)].
  - left. split; [constructor|now left].
  - destruct Keep as [Bad|D]; [destruct (ro d); discriminate|]. destruct (More _ D) as [D' Eq].
    left. split; [rewrite <- Eq; econstructor; rewrite Regions; exact R|now right].
  - subst lw. right. exists b,obj. rewrite Regions, (Dead _ _ Found Life).
    split; [exact Found|]. split; [exact Life|]. split; [exact End|]. split; [exact Cap|].
    split; [exact Ne|]. split; [reflexivity|now apply (keep_singleton _ v)].
Qed.

(** A pointer can outlive the object it names. To tell whether the
    collector has already redirected it, we look at the word in the
    frame, not just the [[capability]] in the IR. A suspended caller
    cannot read the result of a call that has yet to return. *)
Definition demands w md K m ro v fr bp skip :=
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  forall n p, In (n,P) (function_temps f) -> needed f (lf_at fr) n -> ~ In n skip ->
    read_temp pm (lf_store fr) n P = Some (WPtr p) ->
    forall d, pm_lower pm n = HSlot d -> home_lower w K m ro v (word_at v (bp-d)) (ptr_cap p).

Definition waiting w md K m ro v (caller : lframe * Semantics.pending) link :=
  let f := lf_fn (fst caller) in let sy := Abi.module_symbols md in
  forall pl rc, Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
    demands w md K m ro v (fst caller) (link + cx_base (rc_cx rc)) (Single.result_names (pd_res (snd caller))).

(** The collector follows a link for each suspended caller. The
    active function may have added its own link, so we skip that
    link before matching the callers to their stack slots. *)
Definition suspended_demands w md c l v K ro :=
  let s := call_machine c in let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  exists ls, Forall2 (waiting w md K (lc_mem l) ro v) (lc_callers l) ls /\
    (lc_callers l <> [] -> forall pl rc, Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
      linked_prefix v (top_link s s)
        (if rc_framed rc then word_at v (top_link s v) else top_link s v) ls).

Lemma prefix_unique v tail head xs ys : linked_prefix v tail head xs -> linked_prefix v tail head ys ->
  length xs = length ys -> xs = ys.
Proof.
  revert head ys. induction xs as [|x xs IH]; intros head [|y ys] A B E; try discriminate; [reflexivity|].
  destruct A as (-> & _ & A). destruct B as (Eq & _ & B). subst y. f_equal. eapply IH; eauto.
Qed.

Lemma waiting_intro w md c l v K ro entry ls :
  chain md (call_machine c) (lc_callers l) entry v ls -> SelectRep.active md entry l v ->
  Forall2 (waiting w md K (lc_mem l) ro v) (lc_callers l) ls -> suspended_demands w md c l v K ro.
Proof.
  intros Chain (pl & rc & P & C & Body) All. exists ls. split; [exact All|].
  intros _ plan ctx Plan Ctx. rewrite P in Plan. injection Plan as <-. rewrite C in Ctx. injection Ctx as <-.
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain (body_frame _ _ _ _ _ Body)) as Seen.
  unfold top_link in *. now rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Seen.
Qed.

Lemma waiting_at w md c l v K ro entry ls {A : (lframe * Semantics.pending) -> Z -> Prop} :
  chain md (call_machine c) (lc_callers l) entry v ls -> SelectRep.active md entry l v -> Forall2 A (lc_callers l) ls ->
  suspended_demands w md c l v K ro -> Forall2 (waiting w md K (lc_mem l) ro v) (lc_callers l) ls.
Proof.
  intros Chain (pl & rc & P & C & Body) Count (nodes & All & Read).
  destruct (lc_callers l) as [|x xs] eqn:CS; [inversion Count; constructor|].
  specialize (Read ltac:(discriminate) pl rc P C).
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain (body_frame _ _ _ _ _ Body)) as Seen.
  unfold top_link in *. rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Seen.
  rewrite (prefix_unique _ _ _ _ _ Seen Read (eq_trans (eq_sym (Forall2_length Count)) (Forall2_length All))). exact All.
Qed.

(** A callee can write below its return address. The caller's
    [[lower]] slots lie above that address, so each caller can still
    read the same word when the callee gives control back. *)
Lemma waiting_change w md outer cs entry v ls K m ro t m' :
  chain md outer cs entry v ls -> Forall2 (waiting w md K m ro v) cs ls ->
  m_regions m' = m_regions m -> metadata_kept w v t ->
  (forall p, stack entry + 8 <= p < stack outer + 8 -> bytes t p = bytes v p) ->
  Forall2 (waiting w md K m' ro t) cs ls.
Proof.
  intro Chain. induction Chain as [v|lf pd cs parent before u addr v ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Base Regs Keep Args Bounds Link]; [constructor|].
  intros All Regions Meta Same. rewrite pushed_stack in Same by lia.
  assert (Size : forall cs s ls, chain md outer cs s v ls -> (length ls <= length cs)%nat).
  { intros cs' s links C. clear -C. induction C; [reflexivity|]. destruct (rc_framed rc); simpl; lia. }
  destruct (rc_framed rc) eqn:Framed.
  2: { pose proof (Size _ _ _ Chain). pose proof (Forall2_length All). simpl in *. lia. }
  inversion All as [|? ? ? ? Head Rest]; subst. constructor.
  - intros plan ctx P C n p Class Need Skip Read d Low.
    cbn [fst] in P,C. unfold sy,f in *. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
    pose proof (Head _ _ Plan Ctx n p Class Need Skip Read d Low) as Root.
    change (pm_lower (function_placement (Abi.module_symbols md) (lf_fn lf)) n = HSlot d) in Low.
    unfold function_placement in Low. rewrite Plan,Ctx in Low.
    destruct (home_slot _ _ _ n P d (or_intror (conj eq_refl (eq_sym Low)))) as [key Slot].
    specialize (Bounds (at_slot parent d) (or_introl (ex_intro _ key (ex_intro _ d (conj Slot eq_refl))))).
    pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    unfold word_at in *. rewrite (read_at_agree S64 (bytes t) (bytes v)); [eapply home_change; eauto|].
    intros i I. cbn in I. apply Same. unfold frame_link,at_slot in *. lia.
  - apply IH; try assumption. intros. apply Same. lia.
Qed.

(** A helper can overwrite a frame slot before the next program point.
    We therefore separate the heap it preserves from the evidence for
    the pointers the next instruction needs. *)
Record retained_on w (md : Syntax.module) c l v K ro arrays : Prop := {
  history_at : represents_memory w v (lc_mem l);
  locks_at : coherent v (lock_state w (bytes v) (tls (call_machine c)));
  caches_at : caches_apart (call_machine c) (lock_state w (bytes v) (tls (call_machine c)));
  objects_at : private_heap (call_machine c) K (lc_mem l) ro arrays v;
  data_at : cache_state w K (lc_mem l) ro v;
  protected_at : protected_apart w (call_machine c) K (lc_mem l) arrays v;
  shadows_at : shadow_rules w (call_machine c) K (lc_mem l) arrays v;
  (** The collector must read the same slot counts that the loader
      installed, even after a helper has changed the heap. *)
  metadata_at : metadata_kept w (call_machine c) v
}.

Lemma keep_metadata w u v t : metadata_kept w u v -> metadata_kept w v t -> metadata_kept w u t.
Proof.
  intros First Second x M. destruct (First x M), (Second x M). split; congruence.
Qed.

Definition retained w md c l v := exists K ro arrays, retained_on w md c l v K ro arrays.

(** A nested call leaves each pointer in registers or on the stack
    until the prologue copies it into the new frame. We require the
    lookup to succeed even for a pointer the body ignores. *)
Definition incoming_roots w md K m ro v fr :=
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  forall n, In (P,n) (fn_params f) -> exists addr low p lw,
    lookup n (SelectWire.direct_args md f) = Some (SelectInstall.Pointer addr low) /\
    read_temp pm (lf_store fr) n P = Some (WPtr p) /\
    incoming (Amd64AuditWorld.World v m ro (fun _ => CNone)) low = Some lw /\ home_lower w K m ro v lw (ptr_cap p).

(** At the public entry the function has no stack slots yet. Its
    caller supplies the pointer arguments. Once the prologue has
    installed them, we follow only pointers that the function needs. *)
Definition active_demands w md c l v K ro :=
  match lf_at (lc_frame l), lc_callers l with
  | Enter _ None, [] => forall p, In (WPtr p) (call_arguments c) ->
      consumed K (lc_mem l) (ptr_cap p) /\ exists lw, selection_root (function_lower w) (lc_mem l) ro lw (ptr_cap p)
  | Enter _ None, _::_ => incoming_roots w md K (lc_mem l) ro v (lc_frame l)
  | _, _ => demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []
  end.

(** Before the callee installs its own link, the thread record
    still points to the youngest caller. *)
Definition caller_demands w md c l v K ro :=
  match lf_at (lc_frame l) with
  | Enter _ None => exists ls, Forall2 (waiting w md K (lc_mem l) ro v) (lc_callers l) ls /\
      linked_prefix v (top_link (call_machine c) (call_machine c)) (top_link (call_machine c) v) ls
  | _ => suspended_demands w md c l v K ro
  end.

(** The caller receives a pointer's [[lower]] in RCX before it writes
    the result slot. During that interval we check the register instead
    of the slot, using the same heap and the same suspended callers. *)
Definition current_demands skip w md c l v K ro :=
  match skip with
   | [] => active_demands w md c l v K ro /\
       SelectForwardWindow.forward_roots md K ro l /\ SelectForwardWindow.forward_homes md l
   | [d] => let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
       demands w md K (lc_mem l) ro v fr (get_reg S64 RBP v) [d] /\
       exists p, read_temp pm (lf_store fr) d P = Some (WPtr p) /\
         home_lower w K (lc_mem l) ro v (get_reg S64 RCX v) (ptr_cap p)
   | _ => False end.

Definition resident_with skip w md c l v := exists K ro arrays, retained_on w md c l v K ro arrays /\
  current_demands skip w md c l v K ro /\ caller_demands w md c l v K ro /\
  lock_state w (bytes v) (tls (call_machine c)) = released.

Definition resident := resident_with [].

Lemma at_cut w md c l v K ro : SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  active_demands w md c l v K ro -> current_demands [] w md c l v K ro.
Proof.
  intros Empty Live. split; [exact Live|]. split; intros p q ptr [Win _]; now elim (Empty _ _ _ Win).
Qed.

Definition body_demands w md l u K ro :=
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] /\
  SelectForwardWindow.forward_roots md K ro l /\ SelectForwardWindow.forward_homes md l.

(** ## Entry arguments supply the first roots

    Where can a function get a pointer before it runs its first
    instruction? The caller supplies the arguments and the model fills
    unused slots with integers. Any [[capability]] we find must therefore
    come from a pointer argument. *)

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

(** Two names can share a stack slot. We show that if the function
    reads a pointer there on entry, the caller supplied it. *)
Theorem installed_roots w md c fr st K ro s v pt :
  call_frame (call_function c) (call_arguments c) = Some fr ->
  let pm := lo_place (layout_of md) (call_function c) in
  loaded pm (fr_env fr) st ->
  (forall h, (forall n k, In (n,k) (pm_temps pm) -> occupies pm n k h -> lookup n (fr_env fr) = None) ->
    forall d, st h <> CCap d) ->
  (forall p, In (WPtr p) (call_arguments c) -> consumed K (call_memory c) (ptr_cap p) /\
    exists lw, selection_root (function_lower w) (call_memory c) ro lw (ptr_cap p)) ->
  (forall n b, function_lower w n = Some b -> function_header v b) ->
  entry_bits (function_lower w) pm s st v -> get_reg S64 RBP v = stack s - 8 ->
  demands w md K (call_memory c) ro v (mkLFrame (call_function c) st [] None pt) (get_reg S64 RBP v) [].
Proof.
  intros Frame pm Load Seed Args Headers Bits BP.
  assert (All : forall h cap, st h = CCap cap -> consumed K (call_memory c) cap /\
    exists lw, selection_root (function_lower w) (call_memory c) ro lw cap).
  { intros h cap Cell.
    set (test := fun x => match x with WPtr p => cap_eqb (ptr_cap p) cap | _ => false end).
    assert (Found : existsb test (call_arguments c) = true).
    { destruct (existsb _ _) eqn:E; [reflexivity|]. exfalso.
      eapply entry_cap; [exact Load|exact Seed|exact Cell|]. intros q ptr Lookup Eq.
      apply Bool.not_true_iff_false in E. apply E. apply existsb_exists.
      exists (WPtr ptr). split; [exact (bound_argument _ _ _ _ _ Frame Lookup)|].
      unfold test. rewrite Eq. destruct cap; cbn; auto using Z.eqb_refl; apply name_eqb_true; reflexivity. }
    apply existsb_exists in Found as ([|p|] & InArg & E); try discriminate.
    specialize (Args p InArg). unfold test in E.
    assert (Eq : ptr_cap p = cap).
    { destruct (ptr_cap p), cap; cbn in E; try discriminate; try reflexivity;
        (apply Z.eqb_eq in E || apply name_eqb_true in E); congruence. }
    now rewrite <- Eq. }
  intros n [addr cap] Class _ _ Read d Slot. rewrite BP.
  assert (Member : In (n,P) (pm_temps pm)) by (unfold pm,layout_of; now rewrite allocated_inventory).
  specialize (Bits n d Member Slot). pose proof (LocatedLive.lower_read pm st n addr cap Read) as Cell.
  change (pm_lower pm n = HSlot d) in Slot. rewrite Slot in Cell. rewrite Cell in Bits.
  destruct (All _ _ Cell) as [Use Native]. pose proof (encoded_root _ _ _ _ Bits Native) as Root.
  destruct Root as [Root|(f & -> & Pin)].
  2: { right. exists f. split; [reflexivity|]. split; [exact Pin|now apply (Headers f)]. }
  left. left. split; [exact Root|]. cbn [ptr_cap]. change (cap = CNone \/ K (contents s v d)).
  inversion Root; subst; [now left|]. right. unfold object_cap in Use. destruct (ro _); now destruct Use as [? [_ ?]].
Qed.

(** Before the first instruction the caller still holds every argument.
    No activation of this program is waiting for a return. *)
Theorem retained_entry w md c fr st fuel : SelectRuntime.ready w md c ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  resident w md c (mkLConfig (placed fr st) [] (call_memory c) fuel) (call_machine c).
Proof.
  intros Ready Frame.
  destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & Mem & Machine &
    (_ & (K & Heap & _ & _ & (_ & _ & _ & Args & _) & Data & _ & Shadows & Meta) & _) & Var & _)] _].
  exists K, (read_only u), (arrays_of (call_machine c)). split; [constructor|].
  9: { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) eqn:Blocks; [discriminate|].
       rewrite Var in Frame. injection Frame as <-. split; [apply at_cut; [eapply SelectForwardWindow.arrival; exact Blocks|exact Args]|].
       split; [exists []; split; [constructor|reflexivity]|exact (initial_generation _ _ _ Ready)]. }
  - exact (initial_history _ _ _ Ready).
  - rewrite (initial_generation _ _ _ Ready). split; [constructor|].
    split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - rewrite (initial_generation _ _ _ Ready). intros g Bad. contradiction.
  - cbn [lc_mem]. now rewrite Machine,Mem.
  - exact Data.
  - exact Meta.
  - exact Shadows.
  - intros x M. split; reflexivity.
Qed.

(** ## Private writes leave the retained objects alone

    The processor reports the address range of each store. If all of
    those ranges lie in the private stack or the thread link, neither
    a heap byte nor a pending getter's cache word can change. *)

Lemma retained_heap w md c l v K ro arrays : retained_on w md c l v K ro arrays ->
  heap_on K (lc_mem l) ro arrays v.
Proof. intros H. apply (objects_at _ _ _ _ _ _ _ _ H v eq_refl). intros x _. auto. Qed.

(** ## The heap at a collection

    The heap before a call may still contain objects that no pointer
    needs. We keep only objects the collector can reach from a [[root]].
    A live shadow extends such a path, but a freed target needs only
    its empty header. *)

Lemma traced_heap w K m ro arrays v origin u : heap_on K m ro arrays u ->
  heap_on (fun b => K b /\ traced w K v origin m b) m ro arrays u.
Proof.
  intro Heap. constructor.
  - intros b obj [Keep _]. exact (headers_on _ _ _ _ _ Heap _ _ Keep).
  - intros b obj d r [B _] [D _]. exact (disjoint_on _ _ _ _ _ Heap b obj d r B D).
  - intros b obj [Keep _]. exact (payload_on _ _ _ _ _ Heap _ obj Keep).
  - intros b obj [Keep _]. exact (mapped_on _ _ _ _ _ Heap _ obj Keep).
  - intros b obj [Keep _]. exact (array_on _ _ _ _ _ Heap _ obj Keep).
  - intros b obj [Keep _] F x A d r [D _]. exact (space_on _ _ _ _ _ Heap _ _ Keep F x A d r D).
  - intros b obj [Keep Trace] F a Pos. pose proof (shadows_on _ _ _ _ _ Heap b obj Keep F a Pos) as S.
    unfold shadow_on in *. destruct (arrays b =? 0); [exact S|].
    destruct S as (Lo & Hi & Map & Even & Lower).
    split; [exact Lo|]. split; [exact Hi|]. split; [exact Map|]. split; [exact Even|].
    destruct Lower as [Lower|Function]; [left|now right].
    remember (aux_at m a) as cap eqn:Cap. revert Cap. destruct Lower as [([|d r Found] & Kept)|Redirect]; intro Cap.
    + left. split; [constructor|now left].
    + destruct Kept as [Bad|D]; [destruct (ro d); discriminate|].
      destruct (r_life r) eqn:Life.
      * left. split; [econstructor; exact Found|]. right. split; [exact D|].
        eapply through_shadow; [exact Trace|exact Keep|exact F|exact Pos| |exact Found|exact Life].
        rewrite <- Cap. unfold object_cap. destruct (ro d); auto.
      * pose proof (headers_on _ _ _ _ _ Heap _ _ D Found) as Header. right. exists d,r.
        split; [exact Found|]. split; [exact Life|]. split; [exact (freed_end _ _ _ _ Header Life)|]. auto.
    + now right.
Qed.

(** A shadow can still point to a freed object that the collector drops.
    Its header must stay clear of every surviving object. We know this
    because the headers and arrays occupied separate storage before collection. *)
Lemma traced_apart w s K m ro arrays v origin : protected_apart w s K m arrays v -> heap_on K m ro arrays v ->
  protected_apart w s (fun b => K b /\ traced w K v origin m b) m arrays v.
Proof.
  intros Apart Heap x Word d other [D T] F.
  destruct Word as [R|M|Frame|n g flag Entry Range|g Pending Range|u b obj a lw Change [Keep Trace] Found Pos NZ Read Out Range].
  - apply Apart; auto using protect_reserved.
  - apply Apart; auto using protect_metadata.
  - apply Apart; auto using protect_frame.
  - apply Apart; [eapply protect_data; eassumption|exact D|exact F].
  - apply Apart; [eapply protect_pending; eassumption|exact D|exact F].
  - split; [|exact (proj2 (shadow_apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Apart Heap Change Keep Found Pos NZ Read Range D F))].
    destruct (Z_lt_ge_dec x (d-16)), (Z_lt_ge_dec x (Z.max d (r_end other))); try lia.
    assert (Ne : lw <> d) by (intros ->; apply Out; split; [auto|now exists other]).
    assert (Missing : ~ (K lw /\ exists r, object_region lw (m_regions m) = Some r)).
    { intros [L [r R]]. pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ L D R F Ne). lia. }
    exact (proj1 (Apart _ (protect_shadow _ _ _ _ _ _ _ u b obj a lw Change Keep Found Pos NZ Read Missing Range) d other D F)).
Qed.

Theorem collecting w md c l v K ro arrays origin :
  let K' := fun b => K b /\ traced w K v origin (lc_mem l) b in
  retained_on w md c l v K ro arrays ->
  retained_on w md c l v K' ro arrays /\ rooted w K' v origin (lc_mem l).
Proof.
  intros K' State. pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct State as [Hist Lock Caches Private Data Apart Rules Meta]. split.
  - constructor; try assumption.
    + intros u Map Change. apply traced_heap. now apply Private.
    + intros n g flag Entry a b. destruct (Data n g flag Entry) as (M & N & Hit).
      split; [exact M|]. split; [exact N|]. intros Left Right.
      destruct (Hit Left Right) as (X & Y & Keep & Rest). split; [exact X|]. split; [exact Y|].
      split; [|exact Rest]. split; [exact Keep|]. eapply registered; [exact Entry|]. unfold published, cache_pair. auto.
    + eapply traced_apart; eassumption.
    + eapply shadow_transport; [exact Rules|intros b [B _]; exact B|reflexivity|reflexivity|reflexivity|reflexivity|auto].
  - intros b obj [_ Trace] _. clear obj. induction Trace as [b Slot|n g flag Entry Hit|b r a d target Trace IH Keep F Pos Cap Found Live].
    + now apply direct.
    + eapply registered; eassumption.
    + eapply through_shadow; [exact IH|split; eassumption|exact F|exact Pos|exact Cap|exact Found|exact Live].
Qed.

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
  intros Ready [Hist Lock Apart Heap Data Meta Shadows Saved] Map Change.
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
    apply Change. intro Inside. apply (proj2 (proj2 (initial_data _ _ _ Ready) n g flag Entry x Range)).
    unfold reserved. lia.
  - eapply protected_transport; [exact Meta|reflexivity|exact Eq|].
    intros b obj Keep Found x Inside. eapply proj1. apply Change. intro Private.
    assert (R : reserved (call_machine c) x) by (unfold reserved; lia).
    exact (proj2 (Meta _ (protect_reserved _ _ _ _ _ _ _ R) b obj Keep Found) Inside).
  - eapply shadow_transport; [exact Shadows|auto|reflexivity|reflexivity|exact Map|exact Eq|].
    intros b obj Keep Found x Inside;
    eapply proj1; apply Change; intro Private;
    assert (R : reserved (call_machine c) x) by (unfold reserved; lia);
    exact (proj2 (Meta _ (protect_reserved _ _ _ _ _ _ _ R) b obj Keep Found) Inside).
  - eapply keep_metadata; [exact Saved|]. intros x M. apply Change.
    destruct (proj2 (proj2 (initial_origins _ _ _ Ready)) x M) as [_ Away]. unfold reserved in Away. lia.
Qed.

(** This rule covers every internal instruction, including those that
    do not write memory. The located state stays fixed during the step. *)
Theorem retained_private w md c l {rt code} (a : addresses rt code) h pc line op v act t :
  SelectRuntime.ready w md c -> retained w md c l v ->
  file_decode code line = Some op -> file_step a h pc line v = Some (act,t) -> internal_step a op v ->
  (forall p n, file_attempted a op v p n Write -> forall x, p <= x < p+n ->
    let s := call_machine c in limit s - stack_slack <= x < stack s \/ tls s + 16 <= x < tls s + 24) ->
  retained w md c l t.
Proof.
  intros Ready (K & ro & arrays & H) Decode Step Internal Private.
  destruct (file_step_writes a h pc line op v act t Decode Step Internal) as [Map Writes].
  exists K, ro, arrays. eapply retained_change; [exact Ready|exact H|exact Map|].
  intros x Outside. split; [|now rewrite Map]. destruct (Z.eq_dec (bytes t x) (bytes v x)) as [Eq|Ne]; [exact Eq|].
  destruct (Writes _ Ne) as (p & n & Attempt & Range). exfalso. exact (Outside (Private p n Attempt x Range)).
Qed.
