(** A collector can reclaim an object even though the IR remembers its
    address. At each instruction boundary we keep a set of objects that
    includes every pointer the active frame or a suspended caller still
    needs. At a [[poll]], the proof must also show how the collector can
    find these objects from the frame links. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Dominance.
From Backend Require SelectWire SelectInstall SelectHomes SelectForwardWindow SelectLocalStart SelectLocalHomes.
From Backend Require SelectLocalState SelectLocalInit SelectLocalPrefix.
From Nanofil Require Single.
From Backend Require Import Asm Plan Abi Layout Regs Amd64Word Amd64Memory Amd64Machine
  Amd64Step Amd64Asm Amd64Checks Amd64NativeHeap Amd64StaticUsesLines Amd64AuditWorld
  Amd64AuditInterface Amd64Aux Amd64Published Amd64File Amd64Procedure Amd64AllocatedHome Located LocatedAllocation
  LocatedNeed Gimso SelectHeap SelectRep SelectStack SelectFootprint SelectRuntime SelectDriver SelectFunctionRoot SelectMap SelectMapKeep SelectAuxKeep.
Import ListNotations.
Local Open Scope Z_scope.

(** ## The objects a frame can still use

    What must the collector keep when a function calls the runtime?
    The function can still use some pointers when it resumes. Other
    pointers have already given up their stack slots to new values. *)

Lemma home_evidence w K m ro v lw cap : home_lower w K m ro v lw cap ->
  lower_on K m ro v lw cap /\ (forall b, cap = object_cap b (ro b) -> lw <> addr b -> lw = singleton w).
Proof.
  intros [Data|[(n & -> & Pin & H)|[(d & -> & -> & Pin & H)|(k & i & -> & -> & Held)]]].
  2: { split; [right; left; now exists n|]. intros b E. destruct (ro b); discriminate. }
  2: { split; [right; right; left; now exists d|]. intros b E. destruct (ro b); discriminate. }
  2: { split; [right; right; right; now exists k,i|]. intros b E. destruct (ro b); discriminate. }
  split; [left|]; destruct Data as [Direct|(b & obj & Found & Life & End & Cap & Ne & Name & Header)].
  - now left.
  - right. exists b,obj. auto 8.
  - destruct Direct as [[|d r R] _]; intros b E Diff;
      unfold object_cap in E; repeat match type of E with context [if ?p then _ else _] => destruct p end; congruence.
  - auto.
Qed.


Lemma keep_function w v t n b : metadata_kept w v t -> function_lower w n = Some b ->
  function_header v b -> function_header t b.
Proof.
  intros Same Pin. apply (keep_code _ _ _ _ Same). intros x X. right. right. left.
  exists n,b. split; [exact Pin|now left].
Qed.

Lemma home_change w K (K' : SelectFootprint.tracked) m m' ro ro' v t lw cap :
  home_lower w K m ro v lw cap -> m_regions m' = m_regions m ->
  (forall b, K b -> K' b /\ ro' b = ro b) ->
  (forall k i, handles K k i -> handles K' k i) ->
  (forall b obj, object_region b (m_regions m) = Some obj -> r_life obj = Freed -> ro' b = ro b) ->
  metadata_kept w v t -> home_lower w K' m' ro' t lw cap.
Proof.
  intros [Data|[(n & -> & Pin & Header)|[(d & -> & -> & Pin & Header)|(k & i & -> & -> & Held)]]] Regions More Handles Dead Same.
  2: { right. left. exists n. split; [reflexivity|]. split; [exact Pin|eapply keep_function; eassumption]. }
  2: { right. right. left. exists d. split; [reflexivity|]. split; [reflexivity|]. split; [exact Pin|].
       apply (keep_code _ _ _ _ Same); [intros x X; right; right; right; now exists d|exact Header]. }
  2: { right. right. right. exists k,i. repeat split. now apply Handles. }
  left. destruct Data as [([|d r R] & Keep)|(b & obj & Found & Life & End & Cap & Ne & Name & Header)].
  - left. split; [constructor|now left].
  - destruct Keep as [Bad|(i & Cap & D)]; [destruct (ro d); discriminate|]. assert (i = d) by (unfold object_cap in Cap; destruct (ro i), (ro d); congruence). subst i. destruct (More _ D) as [D' Eq].
    left. split; [rewrite <- Eq; econstructor; rewrite Regions; exact R|right; exists d; now rewrite Eq].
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

Definition excludes_locals fr (K : SelectFootprint.tracked) := forall x n b,
  In (x,n) (local_objects (lf_fn fr)) -> lookup x (lf_locals fr) = Some (Some b) -> ~ K b.

(** The next frame starts after the caller's entire reservation. The caller's
    installed objects occupy only the part before its next declaration. *)
Definition used_end p fr := p + SelectLocalState.cost (lf_fn fr) -
  SelectLocalSpace.budget (SelectLocalState.remaining (lf_at fr)).

Definition empty_ok fr := local_objects (lf_fn fr) = [] -> lf_locals fr = [].

(** A call within this file leaves the registration unchanged. Only
    callers outside this run registered hidden objects. The suspended
    caller's own locals must be distinct from those objects, and
    [excludes_locals] keeps them out of the collector's retained set. *)
Definition resting w md K m ro v p (saved : lframe * Semantics.pending) link :=
  let fr := fst saved in let f := lf_fn fr in let ls := lf_locals fr in
  waiting w md K m ro v saved link /\ (empty_ok fr /\ (local_objects f <> [] -> p <= used_end p fr)) /\
  (local_objects f <> [] -> SelectLocalPrefix.once f = true /\
    (SelectLocalState.unique_bases f ls /\
      forall x n b, In (x,n) (local_objects f) -> lookup x ls = Some (Some b) ->
        ~ SelectRuntime.hidden (SelectRuntime.registered_frame w) b) /\
    excludes_locals fr K /\ fst (local_space w) <= p /\
    p + SelectLocalState.cost f <= snd (local_space w) /\
    forall pl rc, lower_function (module_symbols md) f = Some pl ->
      allocated_context (module_symbols md) f pl = Some rc ->
      let bp := link + cx_base (rc_cx rc) in
      forall x n, In (x,n) (local_objects f) -> SelectLocalInit.layout_ok f pl rc x n = true /\
        if existsb (fun z => name_eqb x (fst z)) (SelectLocalState.remaining (lf_at fr)) then
          lookup x ls = Some None /\ SelectLocalState.uninstalled_at rc bp v x
        else exists b obj root, lookup x ls = Some (Some b) /\
          SelectLocalState.installed_at (p,used_end p fr) rc bp v m x n b /\
          SelectLocalInit.storage rc x = Some (obj,root) /\
          forall j, 0 <= j < ls_padded obj / 8 ->
            home_lower w K m ro v (word_at v (bp-(ls_aux obj-8-8*j)))
              (SelectLocalHomes.local_cap m b n j)).

Fixpoint waiting_all w md K m ro v cs links :=
  match cs,links with
  | [],[] => True
  | saved::rest,link::tail =>
      resting w md K m ro v (SelectLocalState.local_cursor (fst (local_space w)) rest) saved link /\
      waiting_all w md K m ro v rest tail
  | _,_ => False end.

(** The collector follows a link for each suspended caller. The
    active function may have added its own link, so we skip that
    link before matching the callers to their stack slots. *)
Definition suspended_demands w md c l v K ro :=
  let s := call_machine c in let f := lf_fn (lc_frame l) in let sy := Abi.module_symbols md in
  exists ls, waiting_all w md K (lc_mem l) ro v (lc_callers l) ls /\
    (lc_callers l <> [] -> forall pl rc, Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
      linked_prefix v (top_link s s)
        (if rc_framed rc then word_at v (top_link s v) else top_link s v) ls).

Lemma waiting_all_temps w md K m ro v cs ls : waiting_all w md K m ro v cs ls ->
  Forall2 (waiting w md K m ro v) cs ls.
Proof.
  revert ls. induction cs as [|[lf pd] cs IH]; intros [|link ls] Whole; try contradiction; constructor.
  - exact (proj1 (proj1 Whole)).
  - exact (IH ls (proj2 Whole)).
Qed.

Lemma prefix_unique v tail head xs ys : linked_prefix v tail head xs -> linked_prefix v tail head ys ->
  length xs = length ys -> xs = ys.
Proof.
  revert head ys. induction xs as [|x xs IH]; intros head [|y ys] A B E; try discriminate; [reflexivity|].
  destruct A as (-> & _ & A). destruct B as (Eq & _ & B). subst y. f_equal. eapply IH; eauto.
Qed.

Lemma waiting_intro w md c l v K ro entry ls :
  chain md (call_machine c) (lc_callers l) entry v ls -> SelectRep.active md entry l v ->
  waiting_all w md K (lc_mem l) ro v (lc_callers l) ls -> suspended_demands w md c l v K ro.
Proof.
  intros Chain (pl & rc & P & C & Body) All. exists ls. split; [exact All|].
  intros _ plan ctx Plan Ctx. rewrite P in Plan. injection Plan as <-. rewrite C in Ctx. injection Ctx as <-.
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain (body_frame _ _ _ _ _ Body)) as Seen.
  unfold top_link in *. now rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Seen.
Qed.

Lemma waiting_at w md c l v K ro entry ls {A : (lframe * Semantics.pending) -> Z -> Prop} :
  chain md (call_machine c) (lc_callers l) entry v ls -> SelectRep.active md entry l v -> Forall2 A (lc_callers l) ls ->
  suspended_demands w md c l v K ro -> waiting_all w md K (lc_mem l) ro v (lc_callers l) ls.
Proof.
  intros Chain (pl & rc & P & C & Body) Count (nodes & All & Read).
  destruct (lc_callers l) as [|x xs] eqn:CS; [inversion Count; constructor|].
  specialize (Read ltac:(discriminate) pl rc P C).
  pose proof (suspended_prefix _ _ _ _ _ _ _ Chain (body_frame _ _ _ _ _ Body)) as Seen.
  unfold top_link in *. rewrite (proj2 (proj2 (chain_bounds _ _ _ _ _ _ Chain))) in Seen.
  rewrite (prefix_unique _ _ _ _ _ Seen Read (eq_trans (eq_sym (Forall2_length Count))
    (Forall2_length (waiting_all_temps _ _ _ _ _ _ _ _ All)))). exact All.
Qed.

From Backend Require SelectAuxSlot SelectLocalFrame SelectLocalKeep.

Lemma slot_range rc pm d : SelectLocalInit.local_slot rc pm d = true -> 8 <= d <= depth rc.
Proof.
  unfold SelectLocalInit.local_slot,SelectAuxSlot.aux_slot,SelectHomes.spare,SelectInstall.slot_test.
  rewrite !andb_true_iff,!Z.leb_le. tauto.
Qed.

Definition keeps_rows (K : SelectFootprint.tracked) m t := forall b n,
  ~ K b -> object_region b (m_regions m) = Some (mkRegion b (addr b+n) Stack Live) ->
  (forall i, 0 <= i < n -> SelectLocalFrame.exclusive m b (addr b+i)) ->
  object_region b (m_regions t) = Some (mkRegion b (addr b+n) Stack Live) /\
  forall i, 0 <= i < n -> SelectLocalFrame.exclusive t b (addr b+i) /\
    m_bytes t (addr b+i) = m_bytes m (addr b+i) /\ m_aux t (addr b+i) = m_aux m (addr b+i).

Lemma same_rows K m : keeps_rows K m m.
Proof. intros b n _ Found Own. split; [exact Found|]. intros i I. split; [now apply Own|auto]. Qed.

Lemma saved_cell w (K : tracked) m ro v K' t ro' u space f pl rc bp x n b obj root :
  SelectLocalInit.layout_ok f pl rc x n = true -> SelectLocalInit.storage rc x = Some (obj,root) ->
  ~ K b -> keeps_rows K m t ->
  (forall lw cap, home_lower w K m ro v lw cap -> home_lower w K' t ro' u lw cap) ->
  (forall a, bp-depth rc <= a < bp -> bytes u a = bytes v a) ->
  SelectLocalState.installed_at space rc bp v m x n b ->
  (forall j, 0 <= j < ls_padded obj / 8 -> home_lower w K m ro v
    (word_at v (bp-(ls_aux obj-8-8*j))) (SelectLocalHomes.local_cap m b n j)) ->
  SelectLocalState.installed_at space rc bp u t x n b /\
  forall j, 0 <= j < ls_padded obj / 8 -> home_lower w K' t ro' u
    (word_at u (bp-(ls_aux obj-8-8*j))) (SelectLocalHomes.local_cap t b n j).
Proof.
  intros Test Storage Out Rows Move Bytes (Low & End & Align & Row & Own & o & d & Obj & Size & Root & Ptr & Count & Data) Homes.
  destruct (Rows _ _ Out Row Own) as [Found Cells].
  unfold SelectLocalInit.layout_ok in Test. rewrite Storage in Test.
  unfold SelectLocalInit.storage in Storage. rewrite Obj,Root in Storage. injection Storage as -> ->.
  rewrite !andb_true_iff in Test. destruct Test as [[[[[[[[[_ Bound] Pad] _] _] _] D] R] Words] _].
  apply Z.leb_le in Bound. apply Z.eqb_eq in Pad.
  assert (Same : forall q, SelectLocalInit.local_slot rc (allocated_placement f pl rc) q = true ->
    word_at u (bp-q) = word_at v (bp-q)).
  { intros q Good. pose proof (slot_range _ _ _ Good). apply read_at_agree. intros i I. cbn in I. apply Bytes. lia. }
  assert (Both : forall j, 0 <= j < ls_padded obj / 8 ->
    word_at u (bp-(ls_payload obj-8*j)) = word_at v (bp-(ls_payload obj-8*j)) /\
    word_at u (bp-(ls_aux obj-8-8*j)) = word_at v (bp-(ls_aux obj-8-8*j))).
  { intros j J. apply forallb_forall with (x:=Z.to_nat j) in Words; [|apply in_seq; lia].
    rewrite Z2Nat.id in Words by lia. apply andb_true_iff in Words as [P A]. split; now apply Same. }
  split.
  - split; [exact Low|]. split; [exact End|]. split; [exact Align|]. split; [exact Found|].
    split; [intros i I; exact (proj1 (Cells i I))|]. exists obj,root.
    split; [exact Obj|]. split; [exact Size|]. split; [exact Root|].
    split; [rewrite <- Ptr; now apply Same|]. split; [rewrite <- Count; now apply Same|].
    intros i I. rewrite (proj1 (proj2 (Cells i I))), <- (Data i I).
    pose proof (Z.div_mod i 8 ltac:(lia)). pose proof (Z.mod_pos_bound i 8 ltac:(lia)).
    pose proof (Z.div_mod (ls_padded obj) 8 ltac:(lia)).
    replace (bp-ls_payload obj+i) with (bp-(ls_payload obj-8*(i/8))+i mod 8) by lia.
    exact (SelectLocalKeep.same_byte _ _ _ 8 (i mod 8) (proj1 (Both (i/8) ltac:(lia))) ltac:(lia)).
  - intros j J. rewrite (proj2 (Both j J)). apply Move. specialize (Homes j J).
    unfold SelectLocalHomes.local_cap in *. destruct (8*j+8 <=? n) eqn:Inside; [|exact Homes].
    apply Z.leb_le in Inside. now rewrite (proj2 (proj2 (Cells (8*j) ltac:(lia)))).
Qed.

Lemma saved_zero f pl rc bp v u x n : SelectLocalInit.layout_ok f pl rc x n = true ->
  (forall a, bp-depth rc <= a < bp -> bytes u a = bytes v a) ->
  SelectLocalState.uninstalled_at rc bp v x -> SelectLocalState.uninstalled_at rc bp u x.
Proof.
  intros Test Same Zero Framed obj root S. specialize (Zero Framed obj root S).
  rewrite <- Zero. apply read_at_agree. intros i I.
  unfold SelectLocalInit.layout_ok in Test. rewrite S in Test. rewrite !andb_true_iff in Test.
  destruct Test as [[[_ Slot] _] _]. pose proof (slot_range _ _ _ Slot). cbn in I. apply Same. lia.
Qed.

(** A callee can write below its return address. The caller's
    [[lower]] slots lie above that address, so each caller can still
    read the same word when the callee gives control back. *)
Lemma waiting_temps_change w md outer cs entry v ls K m ro t m' :
  chain md outer cs entry v ls -> Forall2 (waiting w md K m ro v) cs ls ->
  m_regions m' = m_regions m -> metadata_kept w v t ->
  (forall p, stack entry + 8 <= p < stack outer + 8 -> bytes t p = bytes v p) ->
  Forall2 (waiting w md K m' ro t) cs ls.
Proof.
  intro Chain. induction Chain as [v|lf pd cs parent before u addr v ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link]; [constructor|].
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

Lemma waiting_change w md outer cs entry v ls K m ro t m' :
  chain md outer cs entry v ls -> waiting_all w md K m ro v cs ls ->
  m_regions m' = m_regions m -> keeps_rows K m m' -> metadata_kept w v t ->
  (forall p, stack entry + 8 <= p < stack outer + 8 -> bytes t p = bytes v p) ->
  waiting_all w md K m' ro t cs ls.
Proof.
  intros Chain All Regions Rows Meta Same.
  pose proof (waiting_temps_change _ _ _ _ _ _ _ _ _ _ _ _ Chain
    (waiting_all_temps _ _ _ _ _ _ _ _ All) Regions Meta Same) as Temps.
  induction Chain as [v|lf pd cs parent before u addr v ls pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link]; [exact I|].
  rewrite pushed_stack in Same by lia. destruct (rc_framed rc) eqn:Framed.
  2: { assert (Size : (length ls <= length cs)%nat).
       { clear -Chain. induction Chain; [reflexivity|]. destruct (rc_framed rc); simpl; lia. }
       pose proof (Forall2_length Temps). simpl in *. lia. }
  inversion Temps as [|? ? ? ? Head Rest]; subst.
  destruct All as [[_ [Done Cases]] More]. split; [|apply IH; try assumption; intros; apply Same; lia].
  split; [exact Head|]. split; [exact Done|]. intro Nonempty.
  destruct (Cases Nonempty) as (Once & Unique & Out & Lo & Hi & Layout).
  split; [exact Once|]. split; [exact Unique|]. split; [exact Out|].
  split; [exact Lo|]. split; [exact Hi|]. intros plan ctx P C. cbn zeta. intros x n Member.
  cbn [fst] in P,C. unfold sy,f in *. rewrite Plan in P. injection P as <-. rewrite Ctx in C. injection C as <-.
  destruct (Layout pl rc Plan Ctx x n Member) as [Test Case]. split; [exact Test|].
  assert (Bytes : let bp := frame_link rc parent + cx_base (rc_cx rc) in
      forall a, bp-depth rc <= a < bp -> bytes t a = bytes v a).
  { intros bp a A. apply Same. pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain)).
    pose proof (proj1 (proj2 (body_frame _ _ _ _ _ Body))). unfold bp,frame_link,at_slot in *. lia. }
  destruct (existsb _ _).
  - exact (conj (proj1 Case) (saved_zero _ _ _ _ _ _ _ _ Test Bytes (proj2 Case))).
  - destruct Case as (b & obj & root & At & Installed & S & Homes).
    exists b,obj,root. split; [exact At|].
    destruct (saved_cell w K m ro v K m' ro t _ _ _ rc _ _ _ _ _ _ Test S
      (Out x n b Member At) Rows ltac:(intros; eapply home_change; eauto) Bytes Installed Homes) as [New Aux]. auto.
Qed.

Lemma lent_stack c x : limit (call_machine c) - stack_slack <= x < stack (call_machine c) + 8 -> lent c x.
Proof.
  assert (Count : forall ks rs r s, s <= snd (fst (bank_locations ks rs r s))).
  { induction ks as [|k ks IH]; intros rs r s; [apply Z.le_refl|].
    cbn [bank_locations]. destruct (float_class k); [destruct (r <? eight)|destruct rs];
      match goal with |- context [bank_locations ks ?ls ?i ?j] =>
        specialize (IH ls i j); destruct (bank_locations ks ls i j) as [[locs n] m]; cbn in IH |- *; lia end. }
  intros Range. left. unfold typed_locations.
  match goal with |- context [bank_locations ?ks ?rs 0 0] => specialize (Count ks rs 0 0) end. lia.
Qed.

(** A caller can save a pointer in one frame and put a spill in
    another. The collector follows the original links and origins to
    find the pointer. The spill needs no place in the chain. *)
Definition surviving s v := forall p o, linked_frame s (saved_origin s) p o ->
  word_at v p = word_at s p /\ word_at v (p+8) = word_at s (p+8) /\
  forall q, aux_storage s (stack s+8) p o q -> same_word s v q.

(** A deeper call lowers the stack pointer. It still sees the same
    array because the caller's slot and the count have survived. *)
Lemma surviving_storage w s v p o q floor : surviving s v -> metadata_kept w s v ->
  linked_frame s (saved_origin s) p o -> listed w o (word_at s o) -> floor <= stack s+8 ->
  aux_storage s (stack s+8) p o q -> aux_storage v floor p o q.
Proof.
  intros Old Meta Link List Low (i & I & Valid & Loc).
  destruct (counts_kept _ _ _ _ Meta List) as (Eq & _ & Counts).
  destruct (array_kept s v _ _ _ _ (proj1 (Counts 16 ltac:(auto))) Valid) as [New Same].
  { intros r R. apply (proj2 (proj2 (Old _ _ Link))). exists i. auto. }
  exists i. rewrite Eq. split.
  - unfold aux_index. now rewrite (proj1 (Counts 16 ltac:(auto))),(proj1 (Counts 36 ltac:(auto))),
      (proj1 (Counts 40 ltac:(auto))).
  - split; [eapply lower_floor; eassumption|now apply Same].
Qed.

Lemma below_prefix v h origin ls q p o : frame_chain v h origin p o ->
  linked_prefix v q (word_at v p) ls -> q <> 0 -> frame_chain v h origin q (word_at v (q+8)).
Proof.
  revert p o. induction ls as [|a ls IH]; intros p o Link Prefix NZ.
  - change (word_at v p = q) in Prefix. subst q. now apply (SelectRuntime.parent _ _ _ p o).
  - destruct Prefix as [Eq [Nonzero Tail]]. change (word_at v p = a) in Eq. subst a.
    exact (IH _ _ (SelectRuntime.parent _ _ _ _ _ Link Nonzero) Tail NZ).
Qed.

Lemma surviving_chain s v h origin ls : surviving s v -> h <> 0 -> linked_prefix v (top s) (word_at v h) ls ->
  forall p o, linked_frame s (saved_origin s) p o -> frame_chain v h origin p o.
Proof.
  intros Same Nonzero Prefix p o Link. induction Link as [NZ|p o Link IH NZ].
  - pose proof (below_prefix v h origin ls _ h origin (current _ _ _ Nonzero) Prefix NZ) as First.
    rewrite (proj1 (proj2 (Same _ _ (current _ _ _ NZ)))) in First.
    unfold saved_origin. apply Z.eqb_neq in NZ. now rewrite NZ.
  - pose proof (proj1 (Same _ _ Link)) as Eq.
    pose proof (SelectRuntime.parent _ _ _ _ _ IH ltac:(congruence)) as Next.
    rewrite Eq,(proj1 (proj2 (Same _ _ (SelectRuntime.parent _ _ _ _ _ Link NZ)))) in Next. exact Next.
Qed.

(** A helper needs the caller's frame links and the locations of its
    roots, but it does not need to know how the caller passed arguments.
    Both entry conventions reserve the stack through the return address.
    Only a fixed entry may lend additional words above that address. *)
Record preservation w md c : Prop := {
  entry_frames : exists K, caller_roots w K (call_machine c) (call_memory c);
  entry_slots : numbered_roots (registered_frame w) w (call_machine c);
  entry_private : forall x, private (registered_frame w) x -> ~ reserved (call_machine c) x;
  entry_origins : origin_tables w md (call_machine c);
  entry_cache : forall n g flag, data_cache w n = Some (g,flag) ->
    forall x, address g <= x < address g + 16 -> ~ reserved (call_machine c) x;
  entry_stable : forall v t m, represents_memory w v m -> private_change (call_machine c) v t ->
    represents_memory w t m /\
    lock_state w (bytes t) (tls (call_machine c)) = lock_state w (bytes v) (tls (call_machine c))
}.

Lemma fixed_preservation w md c : ready w md c -> preservation w md c.
Proof.
  intro Ready. destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & _ & _ &
    (_ & (K & _ & _ & _ & Frames & _ & _ & Origins & _ & _ & Away & Slots & _) & _) & _)] _].
  constructor; [now exists K|exact Slots| |exact Origins| |exact (private_stable _ _ _ Ready)].
  - intros x X [Stack|Other].
    + apply (proj1 (Away x X)). now apply lent_stack.
    + exact (proj1 (Away x X) (or_intror Other)).
  - intros n g flag Row x Range. exact (proj2 (proj2 (initial_data _ _ _ Ready) n g flag Row x Range)).
Qed.

Lemma helper_surviving_by w md c name v t ls : let s := call_machine c in let h := top_link s v in
  preservation w md c -> surviving s v -> stack v <= stack s -> h <> 0 -> h < stack s + 8 ->
  linked_prefix v (top s) (word_at v h) ls -> frame_storage w c name v t -> metadata_kept w s v -> surviving s t.
Proof.
  intros s h Ready Old SP NZ Low Prefix Keep Meta p o Link.
  destruct (entry_frames _ _ _ Ready) as (K & _ & Links & _ & Rows & _).
  destruct (Links p o Link) as (_ & _ & _ & _ & List & Range & _). fold s in Range,List.
  pose proof (surviving_chain _ _ _ 0 _ Old NZ Prefix p o Link) as Seen.
  destruct (proj1 Keep 0 p o Seen ltac:(lia)) as [[A _] [B _]].
  destruct (Old p o Link) as (C & D & Arrays). assert (Ne : p <> h) by lia.
  rewrite A,(proj1 (B (or_introl Ne))). split; [exact C|]. split; [exact D|].
  intros q Q. pose proof (Arrays _ Q) as [X Y].
  assert (Same : same_word v t q).
  { apply (proj2 Keep p o (surviving_chain _ _ _ _ _ Old NZ Prefix p o Link) ltac:(lia)).
    - now rewrite (proj1 (counts_kept _ _ _ _ Meta List)).
    - eapply surviving_storage; [exact Old|exact Meta|exact Link|exact List|lia|exact Q].
    - destruct Q as (i & I & _ & Loc). exact (proj1 (proj2 (proj2 (Rows _ _ Link) i I)) q Loc). }
  destruct Same. split; congruence.
Qed.

Corollary helper_surviving w md c name v t ls : let s := call_machine c in let h := top_link s v in
  ready w md c -> surviving s v -> stack v <= stack s -> h <> 0 -> h < stack s + 8 ->
  linked_prefix v (top s) (word_at v h) ls -> frame_storage w c name v t -> metadata_kept w s v -> surviving s t.
Proof. intros s h R. exact (helper_surviving_by w md c name v t ls (fixed_preservation _ _ _ R)). Qed.

Record holds D w c m v K ro arrays : Prop := {
  bytes_held : frame_unchanged D (call_machine c) v;
  slots_held : typed D w K m ro v;
  space_held : separated D K m arrays v;
  links_held : surviving (call_machine c) v;
  pins_held : forall i, pins D i -> present K m i;
  rows_held : forall b, hidden D b -> ~ K b;
  handles_held : forall k i, handle_pins D k i -> handles K k i
}.

Lemma registered_entry w md c : ready w md c -> exists K ro, registration (registered_frame w) w c K ro.
Proof.
  intros Ready. destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & _ & _ &
    (_ & (K & _ & _ & _ & _ & _ & _ & _ & _ & _ & Reg) & _) & _)] _]. eauto.
Qed.

(** The collector must still find the caller's pointers while another
    function runs. It can follow the caller's saved frame link to read
    those pointers from private stack slots and arrays, even when the
    new function records its own location. *)
Lemma frozen_source w s v B m origin (keep : Z -> Prop) id :
  caller_roots w B s m -> metadata_kept w s v -> surviving s v ->
  (forall x, keep x -> bytes v x = bytes s x /\ mapped v x = mapped s x) ->
  (forall p o, linked_frame s (saved_origin s) p o -> linked_frame v origin p o) ->
  frozen keep s (addr id) ->
  (addr id <> 0 -> traced_slot w v origin (addr id) \/ aux_target w v origin (addr id)) /\
  (origin = saved_origin v -> frozen keep v (addr id)).
Proof.
  intros (_ & Frames & _ & Rows & _) Meta Links Bytes Lift (p & o & L & i & Item).
  destruct (Frames _ _ L) as (_ & _ & NZ & _ & Listed & _ & _ & _ & _ & _ & _ & Read).
  destruct (counts_kept _ _ _ _ Meta Listed) as (Eq & _ & C).
  pose proof (Lift _ _ L) as Next. rewrite <- Eq in Listed.
  cbn zeta in Item. destruct Item as [(I & Span & Word)|(I & NE & j & J & Word)].
  - assert (Index : ordinary v (word_at v o) i).
    { unfold ordinary. rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))). exact I. }
    assert (W : word_at v (p+16+8*i) = addr id).
    { rewrite <- Word. apply read_at_agree. intros k R. apply Bytes,Span. cbn in R. lia. }
    split.
    + intros _. left. exists p,o. split; [exact Next|]. split; [exact NZ|]. split; [exact Listed|].
      exists i. split; [exact Index|]. split; [|exact W]. apply all_mapped_spec. intros k R.
      rewrite (proj2 (Bytes _ (Span (p+16+8*i+k) ltac:(cbn in R; lia)))). exact (proj1 (all_mapped_spec _ _ _) (Read i I) k R).
    + intros E. rewrite E in Next. exists p,o. split; [exact Next|]. exists i. left. auto.
  - assert (Index : aux_index v (word_at v o) i).
    { unfold aux_index. rewrite Eq,(proj1 (C 16 ltac:(auto))),(proj1 (C 36 ltac:(auto))),(proj1 (C 40 ltac:(auto))). exact I. }
    pose proof (proj1 (proj2 (Rows _ _ L) i I)) as Valid.
    assert (Same : forall q, aux_locations s (p+16+8*i) q -> same_word s v q).
    { intros q Q. apply (proj2 (proj2 (Links _ _ L))). exists i. auto. }
    pose proof (proj1 (array_kept _ _ _ _ _ _ (proj1 (C 16 ltac:(auto))) Valid Same)) as New.
    assert (Entry : let a := word_at v (p+16+8*i) in a <> 0 /\ exists j, 0 <= j < word_at v a /\ word_at v (a+8+8*j) = addr id).
    { cbn zeta. rewrite (proj1 (Same _ (or_introl eq_refl))). split; [exact NE|]. exists j.
      rewrite (proj1 (Same _ (or_intror (conj NE (or_introl eq_refl))))),
        (proj1 (Same _ (or_intror (conj NE (or_intror (ex_intro _ j (conj J eq_refl))))))). auto. }
    split.
    + intro Nonzero. right. exists p,o. split; [exact Next|]. split; [exact NZ|]. split; [exact Listed|]. exists i. split; [exact Index|].
      split; [rewrite Eq; apply (lower_floor _ (stack s+8)); [unfold stack; pose proof (get_reg_range S64 RSP s); lia|exact New]|].
      destruct Entry as (A & k & R & W). split; [exact A|]. exists k. auto.
    + intros E. rewrite E in Next. exists p,o. split; [exact Next|]. exists i. right. exact (conj Index Entry).
Qed.

Lemma frozen_trace w s v B m K t origin (keep : Z -> Prop) id :
  caller_roots w B s m -> metadata_kept w s v -> surviving s v ->
  (forall x, keep x -> bytes v x = bytes s x /\ mapped v x = mapped s x) ->
  (forall p o, linked_frame s (saved_origin s) p o -> linked_frame v origin p o) ->
  frozen keep s (addr id) ->
  (addr id <> 0 -> traced w K v origin t id) /\ (origin = saved_origin v -> frozen keep v (addr id)).
Proof.
  intros Roots Meta Links Bytes Lift Word.
  destruct (frozen_source w s v B m origin keep id Roots Meta Links Bytes Lift Word) as [Seen Frozen].
  split; [intro NZ; destruct (Seen NZ); auto using direct, auxiliary|exact Frozen].
Qed.

Lemma present_change w v t K m ro K' m' ro' :
  (forall lw cap, home_lower w K m ro v lw cap -> home_lower w K' m' ro' t lw cap) ->
  forall i, present K m i -> present K' m' i.
Proof.
  intros Move i [I [r F]].
  assert (Old : home_lower w K m ro v (addr i) (object_cap i (ro i))).
  { left. left. split; [now apply RegionRoot with r|right; now exists i]. }
  destruct (Move _ _ Old) as [[[Root [Bad|(j & Eq & J)]]|(j & obj & _ & _ & _ & Eq & Ne & _)]|[(n & Eq & _)|[(x & Eq & _)|(k & d & Eq & _)]]];
    unfold object_cap in *; try solve [destruct (ro i); discriminate];
    assert (i = j) by (destruct (ro i), (ro' j); congruence); subst j; try contradiction.
  split; [exact J|]. inversion Root as [|d obj Found]; unfold object_cap in *; [destruct (ro i); congruence|].
  assert (i = d) by (destruct (ro i), (ro' d); congruence). subst d. now exists obj.
Qed.

Lemma held_change_by w md c v t K m ro arrays K' m' ro' arrays' :
  preservation w md c -> holds (registered_frame w) w c m v K ro arrays ->
  frame_unchanged (registered_frame w) v t -> surviving (call_machine c) t ->
  separated (registered_frame w) K' m' arrays' t ->
  (forall b, hidden (registered_frame w) b -> K' b -> K b) ->
  (forall lw cap, home_lower w K m ro v lw cap -> home_lower w K' m' ro' t lw cap) ->
  holds (registered_frame w) w c m' t K' ro' arrays'.
Proof.
  intros Ready [Same Slots Space Old Pins Rows Handles] Keep Links Apart Back Move. constructor; try assumption.
  - intros x X. destruct (Same x X), (Keep x X). split; congruence.
  - intros p cap Slot. apply Move. replace (word_at t p) with (word_at v p); [now apply Slots|].
    pose proof (entry_slots _ _ _ Ready) as Numbers.
    symmetry. apply read_at_agree. intros i I. cbn in I. apply Keep. apply (proj1 (Numbers _ _ Slot)). lia.
  - intros i P. eapply present_change; [exact Move|exact (Pins i P)].
  - intros b Row New. exact (Rows b Row (Back b Row New)).
  - intros k i P. assert (Home : home_lower w K m ro v (addr i) (Special k i)).
    { right. right. right. exists k,i. auto. }
    destruct (Move _ _ Home) as [[[_ [Bad|(j & Eq & _)]]|(j & obj & _ & _ & _ & Eq & _)]|[(n & Bad & _)|[(x & Bad & _)|(h & j & Eq & _ & Held)]]];
      try discriminate; try solve [unfold object_cap in Eq; destruct (ro' j); discriminate].
    now injection Eq as <- <-.
Qed.

Corollary held_change w md c v t K m ro arrays K' m' ro' arrays' :
  ready w md c -> holds (registered_frame w) w c m v K ro arrays ->
  frame_unchanged (registered_frame w) v t -> surviving (call_machine c) t ->
  separated (registered_frame w) K' m' arrays' t ->
  (forall b, hidden (registered_frame w) b -> K' b -> K b) ->
  (forall lw cap, home_lower w K m ro v lw cap -> home_lower w K' m' ro' t lw cap) ->
  holds (registered_frame w) w c m' t K' ro' arrays'.
Proof. intro R. exact (held_change_by w md c v t K m ro arrays K' m' ro' arrays' (fixed_preservation _ _ _ R)). Qed.

(** At a borrowed call the active link sits below the caller's stack.
    The prefix ends at the link the caller supplied on entry. *)
Definition helper_prefix c v := let s := call_machine c in let h := top_link s v in
  stack v <= stack s /\ h <> 0 /\ h < stack s + 8 /\
  exists ls, linked_prefix v (top s) (word_at v h) ls.

Lemma held_helper w md c v t K m ro arrays K' m' ro' arrays' rt name :
  ready w md c -> honest w rt -> checked_input w name v -> borrows w c name v ->
  Amd64Flow.call_helper rt name v = Some t -> helper_prefix c v ->
  metadata_kept w (call_machine c) v ->
  holds (registered_frame w) w c m v K ro arrays ->
  (separated (registered_frame w) K m arrays v -> separated (registered_frame w) K' m' arrays' t) ->
  (forall b, hidden (registered_frame w) b -> K' b -> K b) ->
  (forall lw cap, metadata_kept w v t -> home_lower w K m ro v lw cap -> home_lower w K' m' ro' t lw cap) ->
  holds (registered_frame w) w c m' t K' ro' arrays'.
Proof.
  intros Ready H Valid Loan Call (SP & NZ & Low & ls & Prefix) Initial Held Space Back Move.
  destruct (borrowed_ok _ _ H _ _ _ _ Valid Loan Call) as (_ & _ & _ & _ & Meta & Frames & _).
  eapply held_change; [exact Ready|exact Held|apply (registered_ok _ _ H _ _ _ _ Valid Loan Call)| | |exact Back|].
  - destruct (registered_entry _ _ _ Ready) as (_ & _ & Range & _).
    intros x X. exact (proj1 (Range x X)).
  - eapply helper_surviving; [exact Ready|exact (links_held _ _ _ _ _ _ _ _ Held)|eassumption..].
  - apply Space. exact (space_held _ _ _ _ _ _ _ _ Held).
  - intros lw cap. now apply Move.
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
  metadata_at : metadata_kept w (call_machine c) v;
  outside_at : holds (registered_frame w) w c (lc_mem l) v K ro arrays;
  hidden_at : forall b, hidden (registered_frame w) b -> exists e,
    object_region b (m_regions (lc_mem l)) = Some (mkRegion b e Stack Live)
}.

Lemma keep_metadata w u v t : metadata_kept w u v -> metadata_kept w v t -> metadata_kept w u t.
Proof.
  intros First Second x M. destruct (First x M), (Second x M). split; congruence.
Qed.

Definition retained w md c l v := exists K ro arrays, retained_on w md c l v K ro arrays.

(** A nested call leaves each pointer in registers or on the stack
    until the prologue copies it into the new frame. We require the
    lookup to succeed even for a pointer the body ignores. *)
Definition body_sources f := sources (body_params f)
  (fst (fst (typed_locations (fast_params (body_params f)) Registers))) [].

Lemma fixed_body_params f : variadic_func f = false -> body_params f = fn_params f.
Proof. unfold body_params. now intros ->. Qed.

Definition incoming_roots w md K m ro v fr :=
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  let src := if variadic_func f then body_sources f else SelectWire.direct_args md f in
  forall n, In (P,n) (body_params f) -> exists addr low p lw,
    lookup n src = Some (Pointer addr low) /\
    read_temp pm (lf_store fr) n P = Some (WPtr p) /\
    incoming (Amd64AuditWorld.World v m ro (fun _ => CNone)) low = Some lw /\ home_lower w K m ro v lw (ptr_cap p).

(** At the public entry the function has no stack slots yet. Its
    caller supplies the pointer arguments. Once the prologue has
    installed them, we follow only pointers that the function needs. *)
Definition active_demands w md c l v K ro :=
  match lf_at (lc_frame l), lc_callers l with
  | Enter _ None, [] => public_packet w c K ro
  | Enter _ None, _::_ => incoming_roots w md K (lc_mem l) ro v (lc_frame l)
  | _, _ => demands w md K (lc_mem l) ro v (lc_frame l) (get_reg S64 RBP v) []
  end.

(** Before the callee installs its own link, the thread record
    still points to the youngest caller. *)
Definition caller_demands w md c l v K ro :=
  match lf_at (lc_frame l) with
  | Enter _ None => exists ls, waiting_all w md K (lc_mem l) ro v (lc_callers l) ls /\
      linked_prefix v (top_link (call_machine c) (call_machine c)) (top_link (call_machine c) v) ls
  | _ => suspended_demands w md c l v K ro
  end.

(** The caller receives a pointer's [[lower]] in RCX before it writes
    the result slot. During that interval we check the register instead
    of the slot, using the same heap and the same suspended callers. *)
Definition current_demands skip w md c l v K ro :=
  match skip with
   | [] => active_demands w md c l v K ro /\
       SelectForwardWindow.forward_roots md K ro l v /\ SelectForwardWindow.forward_homes md l
   | [d] => let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
       demands w md K (lc_mem l) ro v fr (get_reg S64 RBP v) [d] /\
       exists p, read_temp pm (lf_store fr) d P = Some (WPtr p) /\
         home_lower w K (lc_mem l) ro v (get_reg S64 RCX v) (ptr_cap p)
   | _ => False end.

(** The machine stores a local in its own [[frame]]. The collector must
    never rely on finding the same bytes at the base that the IR chose. *)
Definition local_roots w md c l v K ro := excludes_locals (lc_frame l) K /\
  SelectLocalHomes.local_homes w md c l v K ro.

Lemma empty_locals w md c l v K ro : local_objects (lf_fn (lc_frame l)) = [] -> local_roots w md c l v K ro.
Proof.
  intro Empty. split; [|now apply SelectLocalHomes.absent].
  intros x n b Member. rewrite Empty in Member. contradiction.
Qed.

Definition resident_with skip w md c l v := exists K ro arrays, retained_on w md c l v K ro arrays /\
  local_roots w md c l v K ro /\
  current_demands skip w md c l v K ro /\ caller_demands w md c l v K ro /\
  mapped_slots w (call_machine c) K (lc_mem l) v /\
  lock_state w (bytes v) (tls (call_machine c)) = released.

Definition resident := resident_with [].

Lemma at_cut w md c l v K ro : SelectForwardWindow.vacant (lf_fn (lc_frame l)) (lf_at (lc_frame l)) ->
  active_demands w md c l v K ro -> current_demands [] w md c l v K ro.
Proof.
  intros Empty Live. split; [exact Live|]. split; intros p q ptr [Win _]; now elim (Empty _ _ _ Win).
Qed.

Definition body_demands w md l u K ro :=
  demands w md K (lc_mem l) ro u (lc_frame l) (get_reg S64 RBP u) [] /\
  SelectForwardWindow.forward_roots md K ro l u /\ SelectForwardWindow.forward_homes md l.

(** ## Entry arguments supply the first roots

    The prologue copies the caller's pointer arguments into stack
    slots. It leaves the heap alone, so the callee can still use
    the same objects that the caller kept alive. *)

Definition public_bits w c cap lw := forall K ro, public_packet w c K ro ->
  home_lower w K (call_memory c) ro (call_machine c) lw cap.

Definition public_root w c u low cap := exists lw, incoming u low = Some lw /\ public_bits w c cap lw.

Lemma public_pair w c u K ro : initial u = call_machine c -> public_packet w c K ro ->
  paired u (public_root w c u) (args_of (call_function c)) (bindings (call_function c) (call_arguments c)).
Proof.
  intros Init Pair n. specialize (Pair n). cbn zeta in Pair.
  destruct (lookup n (args_of (call_function c))) as [[k loc|addr low]|] eqn:A,
    (lookup n (bindings (call_function c) (call_arguments c))) as [[z|p|d]|] eqn:B;
    try contradiction; try exact I.
  all: try solve [destruct k; unfold describes,incoming_float,incoming,root_word,Amd64AuditWorld.sp; rewrite ?Init; exact Pair].
  destruct Pair as [Addr (lw & Word & Root)]. split.
  - unfold incoming,root_word,Amd64AuditWorld.sp. rewrite Init. exact Addr.
  - exists lw. split; [unfold incoming,root_word,Amd64AuditWorld.sp; rewrite Init; exact Word|].
    intros K' ro' Other. specialize (Other n). cbn zeta in Other. rewrite A,B in Other.
    destruct Other as [_ (x & Read & Value)].
    unfold incoming,root_word,Amd64AuditWorld.sp in Word,Read. cbn [initial] in Word,Read.
    rewrite Word in Read. injection Read as <-. exact Value.
Qed.

Lemma installed_roots w md c st K ro v pt :
  let f := call_function c in let pm := lo_place (layout_of md) f in let s := call_machine c in
  public_packet w c K ro -> metadata_kept w s v -> SelectHomes.installed_bits (public_bits w c) pm s st v ->
  get_reg S64 RBP v = stack s - 8 ->
  demands w md K (call_memory c) ro v (mkLFrame f st [] None pt) (get_reg S64 RBP v) [].
Proof.
  intros f pm s Args Meta Bits BP n [addr cap] Class _ _ Read d Slot. rewrite BP.
  assert (Member : In (n,P) (pm_temps pm)) by (unfold pm,layout_of; now rewrite LocatedNeed.allocated_inventory).
  specialize (Bits n d Member Slot). pose proof (LocatedLive.lower_read pm st n addr cap Read) as Cell.
  change (pm_lower pm n = HSlot d) in Slot. rewrite Slot in Cell. rewrite Cell in Bits.
  eapply home_change; [exact (Bits K ro Args)|reflexivity|auto|auto|auto|exact Meta].
Qed.

(** Before the first instruction the caller still holds every argument.
    No activation of this program is waiting for a return. *)
Theorem retained_entry w md c fr st fuel : SelectRuntime.ready w md c ->
  call_frame (call_function c) (call_arguments c) = Some fr ->
  resident w md c (mkLConfig (placed fr st) [] (call_memory c) fuel) (call_machine c).
Proof.
  intros Ready Frame.
  destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & Mem & Machine &
    (_ & (K & Heap & _ & _ & Map & Args & Data & _ & Shadows & Meta & _ & _ & Space & Slots & Pins & Handles & Rows & Live) & _) & Var)] _].
  exists K, (read_only u), (arrays_of (call_machine c)). split; [constructor|].
  11: { unfold call_frame in Frame. destruct (_ <? _)%nat; [discriminate|]. destruct (fn_blocks _) eqn:Blocks; [discriminate|].
       rewrite Var in Frame. injection Frame as <-. split.
       { split; [intros x n base Member Eq|intros pl rc P C F x n base obj root Member Eq];
           change (lookup x (SelectLocalStart.pending (call_function c)) = Some (Some base)) in Eq;
           rewrite (SelectLocalStart.undeclared (call_function c) x n Member) in Eq; discriminate. }
       split; [apply at_cut; [eapply SelectForwardWindow.arrival; exact Blocks|exact Args]|].
       split; [exists []; split; [constructor|reflexivity]|]. split; [|exact (initial_generation _ _ _ Ready)].
       exact (initial_slots _ _ _ _ Map). }
  - exact (initial_history _ _ _ Ready).
  - rewrite (initial_generation _ _ _ Ready). split; [constructor|].
    split; [intros x Bad; contradiction|]. split; [auto|constructor].
  - rewrite (initial_generation _ _ _ Ready). intros g Bad. contradiction.
  - cbn [lc_mem]. now rewrite Machine,Mem.
  - exact Data.
  - exact Meta.
  - exact Shadows.
  - intros x M. split; reflexivity.
  - constructor; [intros x X|exact Slots|exact Space|intros p o Link|intros i P; exact (proj2 (Pins _ P))|exact Rows|
      intros k i P; exact (proj2 (Handles _ _ P))]; repeat split; reflexivity.
  - exact Live.
Qed.

(** ## Private writes leave the retained objects alone

    The processor reports the address range of each store. If all of
    those ranges lie in the private stack or the thread link, neither
    a heap byte nor a pending getter's cache word can change. *)

Lemma retained_heap w md c l v K ro arrays : retained_on w md c l v K ro arrays ->
  heap_on K (lc_mem l) ro arrays v.
Proof. intros H. apply (objects_at _ _ _ _ _ _ _ _ H v eq_refl). intros x _. auto. Qed.

Lemma pin_at_cut w md c l v K ro arrays origin ls :
  ready w md c -> retained_on w md c l v K ro arrays -> top v <> 0 ->
  linked_prefix v (top (call_machine c)) (word_at v (top v)) ls ->
  forall i, pins (registered_frame w) i -> traced w K v origin (lc_mem l) i.
Proof.
  intros Ready State NZ Prefix i P.
  destruct (initial_call _ _ _ Ready) as [[_ (spec & u & _ & _ & _ & _ &
    (_ & (B & _ & _ & _ & Roots & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pins & _) & _) & _)] _].
  destruct (outside_at _ _ _ _ _ _ _ _ State) as [Bytes _ _ Links Held].
  destruct (Held i P) as [Ki [obj F]].
  pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) _ _ Ki F)).
  exact (proj1 (frozen_trace _ _ _ _ _ K (lc_mem l) origin _ i Roots (metadata_at _ _ _ _ _ _ _ _ State) Links Bytes
    (surviving_chain _ _ _ _ _ Links NZ Prefix) (proj1 (Pins i P))) ltac:(lia)).
Qed.

(** ## The heap at a collection

    The heap before a call may still contain objects that no pointer
    needs. We keep only objects the collector can reach from a [[root]].
    A live shadow extends such a path, but a freed target needs only
    its empty header. *)

Definition cut K (P : oid -> Prop) (H : special_kind -> oid -> Prop) :=
  Track (fun b => members K b /\ P b) (fun k i => handles K k i /\ H k i).
Lemma cut_plain K P H :
  let J := cut (plain K) P H in
  (forall b, J b <-> K b /\ P b) /\ (forall k i, handles J k i <-> False).
Proof. cbn. intuition. Qed.

Definition follows (K : SelectFootprint.tracked) m (P : oid -> Prop) (H : special_kind -> oid -> Prop) :=
  (forall b obj a k i, P b -> K b -> object_region b (m_regions m) = Some obj ->
   pointer_position (addr b) obj a -> aux_at m a = Special k i -> H k i) /\
  forall b obj a d target,
  P b -> K b -> object_region b (m_regions m) = Some obj -> pointer_position (addr b) obj a ->
  (aux_at m a = Obj d \/ aux_at m a = Ro d) -> object_region d (m_regions m) = Some target ->
  r_life target = Live -> P d.

Lemma narrow_heap K m ro arrays u P H : follows K m P H -> heap_on K m ro arrays u ->
  heap_on (cut K P H) m ro arrays u.
Proof.
  intros [Specials Follow] Heap. constructor.
  - intros b obj [Keep _]. exact (headers_on _ _ _ _ _ Heap _ _ Keep).
  - intros b obj d r [B _] [D _]. exact (disjoint_on _ _ _ _ _ Heap b obj d r B D).
  - intros b obj [Keep _]. exact (payload_on _ _ _ _ _ Heap _ obj Keep).
  - intros b obj [Keep _]. exact (mapped_on _ _ _ _ _ Heap _ obj Keep).
  - intros b obj [Keep _]. exact (array_on _ _ _ _ _ Heap _ obj Keep).
  - intros b obj [Keep _] F x A d r [D _]. exact (space_on _ _ _ _ _ Heap _ _ Keep F x A d r D).
  - intros b obj [Keep Trace] F a Pos. pose proof (shadows_on _ _ _ _ _ Heap b obj Keep F a Pos) as S.
    unfold shadow_on in *. destruct (arrays b =? 0); [exact S|].
    destruct S as (Lo & Hi & Map & Pair & Even & Lower).
    split; [exact Lo|]. split; [exact Hi|]. split; [exact Map|]. split; [exact Pair|]. split; [exact Even|].
    destruct Lower as [Lower|[Function|[Outside|(k & i & Eq & Addr & Held)]]]; [left|right; now left|right; right; now left|].
    2: { right. right. right. exists k,i. split; [exact Eq|]. split; [exact Addr|].
         split; [exact Held|]. eapply Specials; eassumption. }
    remember (aux_at m a) as cap eqn:Cap. revert Cap. destruct Lower as [([|d r Found] & Kept)|Redirect]; intro Cap.
    + left. split; [constructor|now left].
    + destruct Kept as [Bad|(i & Eq & D)]; [destruct (ro d); discriminate|].
      assert (i = d) by (unfold object_cap in Eq; destruct (ro i), (ro d); congruence). subst i.
      destruct (r_life r) eqn:Life.
      * left. split; [econstructor; exact Found|]. right. exists d. split; [reflexivity|]. split; [exact D|].
        eapply Follow; [exact Trace|exact Keep|exact F|exact Pos| |exact Found|exact Life].
        rewrite <- Cap. unfold object_cap. destruct (ro d); auto.
      * pose proof (headers_on _ _ _ _ _ Heap _ _ D Found) as Header. right. exists d,r.
        split; [exact Found|]. split; [exact Life|]. split; [exact (freed_end _ _ _ _ Header Life)|]. auto.
    + now right.
  - intros b obj [Keep _]. exact (ends_aligned _ _ _ _ _ Heap b obj Keep).
  - intros b a q [Keep _] Box. destruct (boxes_on _ _ _ _ _ Heap b a q Keep Box) as [Away Unique].
    split; [intros d r x [D _]; exact (Away d r x D)|intros d y r [D _]; exact (Unique d y r D)].
  - intros k i [Held _]. exact (special_headers _ _ _ _ _ Heap _ _ Held).
  - intros k i h j [I _] [J _]. exact (special_unique _ _ _ _ _ Heap _ _ _ _ I J).
  - intros x (k & i & [Held _] & Range) b obj [B _]. eapply special_space; [exact Heap| |exact B].
    now exists k,i.
Qed.

(** A shadow can still point to a freed object that the collector drops.
    Its header must stay clear of every surviving object. We know this
    because the headers and arrays occupied separate storage before collection. *)
Lemma narrow_apart w s K m ro arrays v (P : oid -> Prop) H : protected_apart w s K m arrays v -> heap_on K m ro arrays v ->
  protected_apart w s (cut K P H) m arrays v.
Proof.
  intros Apart Heap x Word d other [D T] F.
  destruct Word as [R|M|Frame|n g flag Entry Range|g Pending Range|u b obj a lw Change [Keep Trace] Found Pos NZ Read Out Range].
  - apply Apart; auto using protect_reserved.
  - apply Apart; auto using protect_metadata.
  - apply Apart; auto using protect_frame.
  - apply Apart; [eapply protect_data; eassumption|exact D|exact F].
  - apply Apart; [eapply protect_pending; eassumption|exact D|exact F].
  - split; [|exact (proj2 (shadow_apart _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Apart Heap Change Keep Found Pos NZ Read Range D F))].
    destruct (Z_lt_ge_dec x (addr d-16)), (Z_lt_ge_dec x (Z.max (addr d) (r_end other))); try lia.
    assert (Ne : lw <> addr d) by (intros ->; apply Out; exists d,other; repeat split; assumption).
    assert (Missing : ~ (exists i r, addr i = lw /\ K i /\ object_region i (m_regions m) = Some r)).
    { intros (i & r & Lower & L & R). pose proof (disjoint_on _ _ _ _ _ Heap _ _ _ _ L D R F ltac:(congruence)). lia. }
    exact (proj1 (Apart _ (protect_shadow _ _ _ _ _ _ _ u b obj a lw Change Keep Found Pos NZ Read Missing Range) d other D F)).
Qed.

Theorem narrow_retained w md c l v K ro arrays origin P H :
  follows K (lc_mem l) P H -> (forall b, traced w K v origin (lc_mem l) b -> P b) ->
  (forall k i, marked w K v origin (lc_mem l) k i -> H k i) ->
  retained_on w md c l v K ro arrays ->
  (forall p cap, roots (registered_frame w) p cap -> word_at v p <> 0 -> traced_slot w v origin (word_at v p) \/ aux_target w v origin (word_at v p)) ->
  (forall i, pins (registered_frame w) i -> traced w K v origin (lc_mem l) i) ->
  (forall k i, handle_pins (registered_frame w) k i -> marked w K v origin (lc_mem l) k i) ->
  retained_on w md c l v (cut K P H) ro arrays.
Proof.
  intros Follow Include Marks State Seen Scan ScanH. pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  destruct State as [Hist Lock Caches Private Data Apart Rules Meta [Same Slots Space Links Pins Rows Handles] Live].
  - constructor; try assumption.
    + intros u Map Change. apply narrow_heap; [exact Follow|now apply Private].
    + intros n g flag Entry a b. destruct (Data n g flag Entry) as (M & N & Hit).
      split; [exact M|]. split; [exact N|]. intros Left Right.
      destruct (Hit Left Right) as (X & Y & Keep & Rest). split; [exact X|]. split; [exact Y|].
      split; [|exact Rest]. split; [exact Keep|]. apply Include. eapply registered; [exact Entry|]. unfold published, cache_pair. auto.
    + eapply narrow_apart; eassumption.
    + eapply shadow_transport; [exact Rules|exact Heap|intros b [B _]; exact B|intros k i [I _]; exact I|reflexivity|reflexivity|reflexivity|reflexivity|auto].
    + constructor; [exact Same| | |exact Links| |intros b B [New _]; exact (Rows b B New)|
        intros k i Pin; split; [now apply Handles|now apply Marks,ScanH]].
      2: { intros x X. destruct (Space x X) as [Out Other]. split.
           - intros (k & i & [Held _] & Range). apply Out. now exists k,i.
           - intros b obj [B _]. exact (Other b obj B). }
      2: { intros i Pinned. destruct (Pins _ Pinned) as [I R]. split; [split; [exact I|now apply Include,Scan]|exact R]. }
      intros p cap Slot. destruct (Slots _ _ Slot) as [Word|[Function|[Outside|(k & i & Eq & Addr & Held)]]]; [left|right; now left|right; right; now left|].
      2: { right. right. right. exists k,i. split; [exact Eq|]. split; [exact Addr|]. split; [exact Held|].
           apply Marks. destruct (special_headers _ _ _ _ _ Heap _ _ Held) as [[Range _] _].
           destruct (Seen _ _ Slot ltac:(lia)) as [Direct|Aux]; [left|right; left]; now rewrite <- Addr. }
      destruct Word as [[Root [Null|Keep]]|Redirect]; [left; auto| |now right].
      left. split; [exact Root|]. destruct (cap_eqb cap CNone) eqn:Null.
      * left. destruct cap; discriminate || reflexivity.
      * destruct Keep as (i & Cap & Keep). right. exists i. split; [exact Cap|]. split; [exact Keep|]. apply Include.
        inversion Root as [|b obj Found]; subst; [unfold object_cap in *; destruct (ro i); congruence|].
        assert (i = b) by (unfold object_cap in *; destruct (ro i), (ro b); congruence). subst i.
        pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep Found)). destruct (Seen _ _ Slot ltac:(lia)) as [SlotTrace|Aux]; [apply direct|apply auxiliary]; congruence.
Qed.

Theorem collecting w md c l v (K : tracked) ro arrays origin :
  let K' := scanned w K v origin (lc_mem l) in
  retained_on w md c l v K ro arrays ->
  (forall p cap, roots (registered_frame w) p cap -> word_at v p <> 0 -> traced_slot w v origin (word_at v p) \/ aux_target w v origin (word_at v p)) ->
  (forall i, pins (registered_frame w) i -> traced w K v origin (lc_mem l) i) ->
  (forall k i, handle_pins (registered_frame w) k i -> marked w K v origin (lc_mem l) k i) ->
  retained_on w md c l v K' ro arrays /\ rooted w K' v origin (lc_mem l).
Proof.
  intros K' State Seen Scan ScanH. pose proof (retained_heap _ _ _ _ _ _ _ _ State) as Heap.
  assert (Lift : forall b, traced w K v origin (lc_mem l) b -> traced w K' v origin (lc_mem l) b).
  { intros b Trace. induction Trace as [b Slot|b Array|n g flag Entry Hit|b r a d target Trace IH Keep F Pos Cap Found Live].
    + now apply direct.
    + now apply auxiliary.
    + eapply registered; eassumption.
    + eapply through_shadow; [exact IH|split; eassumption|exact F|exact Pos|exact Cap|exact Found|exact Live]. }
  split.
  - refine (narrow_retained _ _ _ _ _ _ _ _ origin _ _ _ (fun _ t => t) (fun _ _ h => h) State Seen Scan ScanH).
    split; [|apply through_shadow]. intros b obj a k i Trace Keep Found Pos Eq.
    right. right. exists b,obj,a. split; [exact Trace|]. split; [exact Keep|]. split; [exact Found|].
    split; [|now split]. destruct (r_life obj) eqn:Life; [reflexivity|].
    pose proof (freed_end _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep Found) Life).
    unfold pointer_position in Pos. lia.
  - split; [intros k i [Held _]; exact (proj1 (proj2 (proj2 (proj2 (shadows_at _ _ _ _ _ _ _ _ State)))) k i Held)|].
    split; [|intros b obj [_ Trace] _; now apply Lift].
    intros k i [_ [Slot|[Aux|(b & obj & a & Trace & Keep & Rest)]]]; [now left|right; now left|].
    right. right. exists b,obj,a. split; [now apply Lift|]. split; [now split|exact Rest].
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

Lemma private_metadata_by w md c v t : preservation w md c -> private_change (call_machine c) v t ->
  metadata_kept w v t.
Proof.
  intros Ready Change x M. apply Change.
  destruct (proj2 (proj2 (entry_origins _ _ _ Ready)) x M) as [_ Away]. unfold reserved,cc,cc_at in *. lia.
Qed.

Corollary private_metadata w md c v t : SelectRuntime.ready w md c -> private_change (call_machine c) v t ->
  metadata_kept w v t.
Proof. intro R. exact (private_metadata_by w md c v t (fixed_preservation _ _ _ R)). Qed.

Lemma retained_change_by w md c l v t K ro arrays : preservation w md c ->
  retained_on w md c l v K ro arrays -> mapped t = mapped v -> private_change (call_machine c) v t ->
  retained_on w md c l t K ro arrays.
Proof.
  intros Ready [Hist Lock Apart Heap Data Meta Shadows Saved Held Live] Map Change.
  destruct (entry_stable _ _ _ Ready _ _ _ Hist Change) as [Next Eq].
  pose proof (Heap v eq_refl ltac:(intros x _; split; reflexivity)) as Current.
  pose proof (private_shadow _ _ _ _ _ _ _ Meta Change) as Same.
  constructor; try assumption.
  - rewrite Eq. destruct Lock as (Unique & Active & Empty & Pending).
    split; [exact Unique|]. split; [exact Active|]. split; [exact Empty|].
    apply Forall_forall. intros a Member. apply Forall_forall with (x:=a) in Pending; [|exact Member].
    destruct Pending as [[M1 [M2 [B1 B2]]] Nonzero]. split; [|exact Nonzero].
    assert (Keep : forall x, address a <= x -> x + 8 <= address a + 16 -> word_at t x = word_at v x).
    { intros x Lo Hi. apply read_at_agree. intros i R. cbn in R.
      eapply proj1. apply Change. intro Range. apply (Apart a Member (x+i) ltac:(lia)). unfold reserved,cc,cc_at in *. lia. }
    unfold cache_pair, accessible in *. rewrite Map, !Keep by lia. auto.
  - now rewrite Eq.
  - intros u Mu Cu. apply Heap; [congruence|]. intros x Outside.
    destruct (Change x Outside), (Cu x Outside). split; congruence.
  - apply (cache_unchanged _ _ _ _ v t Data). intros n g flag Entry x Range.
    apply Change. intro Inside. apply (entry_cache _ _ _ Ready n g flag Entry x Range).
    unfold reserved,cc,cc_at in *. lia.
  - eapply protected_transport; [exact Meta|exact Current|reflexivity|exact Eq|exact Same].
  - eapply shadow_transport; [exact Shadows|exact Current|auto|auto|reflexivity|reflexivity|exact Map|exact Eq|exact Same].
  - eapply keep_metadata; [exact Saved|exact (private_metadata_by _ _ _ _ _ Ready Change)].
  - eapply held_change_by; [exact Ready|exact Held| | | |auto|].
    + intros x X. apply Change. intro Inside. apply (entry_private _ _ _ Ready x X).
      unfold reserved,cc,cc_at in *. lia.
    + intros p o Link. destruct (entry_frames _ _ _ Ready) as (k & _ & Frames & _ & Rows & _).
      destruct (Frames _ _ Link) as (_ & _ & _ & _ & _ & High & [[Apart' Buffer] _] & _).
      destruct (links_held _ _ _ _ _ _ _ _ Held _ _ Link) as (A & B & Arrays). rewrite <- A,<- B.
      split; [|split]. 1,2: apply read_at_agree; intros i' I; cbn in I; apply Change; intros [R|[R|R]];
        try lia; refine (Buffer _ _ R); lia.
      intros q Q. destruct (Arrays _ Q) as [X Y].
      pose proof (storage_floor _ _ p _ q (stack (call_machine c)+8) (Z.le_refl _) ltac:(lia) Q) as Low.
      destruct Q as (idx & I & _ & Loc). destruct (proj1 (proj2 (proj2 (Rows _ _ Link) idx I)) q Loc) as [Sep Away].
      split; [rewrite <- X|unfold accessible in *; now rewrite Map].
      apply read_at_agree. intros j J. cbn in J. apply Change. intros [R|[R|R]]; try lia. exact (Away (q+j) ltac:(lia) R).
    + intros x X. destruct (space_held _ _ _ _ _ _ _ _ Held x X) as [Out Other]. split; [exact Out|].
      intros b obj B F. destruct (Other b obj B F) as (H & A & Box).
      split; [exact H|]. split; [exact A|]. intros a q Q. apply (Box a q).
      eapply same_box; [reflexivity| |exact Q]. intros r R y Y. exact (Same b r B R y (or_introl Y)).
    + intros lw cap Word. eapply home_change; [exact Word|reflexivity|auto|auto|auto|].
      exact (private_metadata_by _ _ _ _ _ Ready Change).
Qed.

Corollary retained_change w md c l v t K ro arrays : SelectRuntime.ready w md c ->
  retained_on w md c l v K ro arrays -> mapped t = mapped v -> private_change (call_machine c) v t ->
  retained_on w md c l t K ro arrays.
Proof. intro R. exact (retained_change_by w md c l v t K ro arrays (fixed_preservation _ _ _ R)). Qed.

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
  destruct (Writes _ Ne) as (p & n & Attempt & Range). exfalso. apply Outside.
  destruct (Private p n Attempt x Range) as [Stack|Thread]; [now left|right; now left].
Qed.
