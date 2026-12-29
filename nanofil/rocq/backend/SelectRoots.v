(** The collector must find the pointers a function will use when
    it resumes. We show that the compiler saves each pointer's lower
    bound in the part of the stack frame the collector scans for
    ordinary [[root|roots]], before the local arrays and jump buffers. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Dominance.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Fuse Abi Layout Regs Amd64Survives Amd64StaticUsesLines
  Amd64Word Amd64Memory Amd64Machine Amd64Step Located LocatedAllocation LocatedNeed Gimso SelectDriver
  SelectRuntime SelectRetained SelectRep.
From Backend Require RegsProof LocatedSlots LocatedSharedCaps Amd64AllocatedClasses Amd64AllocatedDestination.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** Could a pointer take the slot of a jump buffer by sharing its
    name? The compiler reserves those names even when it adds an
    extra parameter to a variadic function. *)
Lemma not_buffer md f n d : validated md -> In (IFunc f) md -> In (n,P) (function_temps f) -> n <> setjmp_buf d.
Proof.
  intros V F N ->. assert (In (setjmp_buf d,P) (Validate.temp_defs f)) as Def.
  { unfold function_temps,body_params in N. unfold Validate.temp_defs.
    destruct (variadic_func f); [|exact N]. rewrite map_app, <- app_assoc in N.
    apply in_app_iff in N as [A|[Bad|B]]; [apply in_or_app; now left|discriminate|apply in_or_app; now right]. }
  discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V F Def).
Qed.

Definition count p := Zlength (fr_roots (pl_frame p)) - Zlength (pl_sites p) - pl_nlocals p.

Lemma root_prefix sy f pl : lower_function sy f = Some pl ->
  let p := entry_plan f pl in exists ordinary suffix,
    fr_roots (pl_frame p) = ordinary ++ suffix /\ Zlength ordinary = count p /\
    forall k, In (KLower k) suffix -> exists d, k = KTmp (setjmp_buf d).
Proof.
  unfold lower_function,Abi.frame_of. intro Lower.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] in Lower; [|discriminate].
  destruct (all_some _ _) in Lower; [|discriminate]. destruct (public_object _) in Lower; [|discriminate].
  injection Lower as <-. unfold count,entry_plan,share_param_lowers.
  destruct (shared_flights f); cbn [pl_frame fr_roots pl_sites pl_nlocals].
  all: rewrite !app_assoc; rewrite <- app_assoc; do 2 eexists; split; [reflexivity|]; split.
  all: try solve [rewrite !Zlength_correct,!length_app,!length_map; lia].
  all: intros k H; apply in_app_iff in H as [A|B]; [apply in_map_iff in A as [x [Bad _]]; discriminate|];
    apply in_map_iff in B as [x [Eq _]]; exists x; congruence.
Qed.

(** The layout pass writes slots from the head of the list onward.
    A repeated key would select its last occurrence, so the proof
    excludes the key from the suffix rather than assuming uniqueness. *)
Definition indexed base len off := exists i, 0 <= i < len /\ off = base - 16 - 8*i.

Lemma root_offset base pre post slots start k : In k pre -> ~ In k post ->
  exists off, nm_find (key_term k) (fst (fold_left (lower_slot base) (pre ++ post) (slots,start))) = Some off /\
    exists i, start <= i < start + Zlength pre /\ off = base - 16 - 8*i.
Proof.
  intros InPre NotPost. revert slots start. induction pre as [|a pre IH]; [contradiction|].
  intros slots start. rewrite Zlength_correct. cbn [List.length app fold_left lower_slot]. rewrite Nat2Z.inj_succ.
  assert (Dec : forall x y : key, {x = y} + {x <> y}).
  { intros x y. destruct (key_eqb x y) eqn:E.
    - left. now apply RegsProof.key_term_inj,term_eqb_eq.
    - right. intros ->. unfold key_eqb in E. rewrite term_eqb_refl in E. discriminate. }
  destruct (in_dec Dec k pre) as [More|Last].
  - destruct (IH More (nm_add (key_term a) (base - sixteen - eight * start) slots) (start+1)) as (off & At & i & Bounds & Eq).
    exists off. split; [exact At|]. exists i. rewrite Zlength_correct in Bounds. split; [lia|exact Eq].
  - destruct InPre as [->|Bad]; [|contradiction]. exists (base - sixteen - eight * start). split.
    + assert (Keep : forall ks tab j, ~ In k ks ->
        nm_find (key_term k) (fst (fold_left (lower_slot base) ks (tab,j))) = nm_find (key_term k) tab).
      { induction ks as [|x ks Step]; intros tab j Miss; [reflexivity|]. cbn [fold_left lower_slot].
        rewrite Step by (intro Bad; apply Miss; now right). rewrite nm_find_add.
        destruct (name_eqb _ _) eqn:Eq; [|reflexivity]. apply term_eqb_eq,RegsProof.key_term_inj in Eq. subst. apply False_ind. apply Miss. now left. }
      rewrite Keep by (rewrite in_app_iff; tauto). now rewrite nm_find_add,term_eqb_refl.
    + exists start. unfold sixteen,eight. split; [lia|reflexivity].
Qed.

(** Sharing a parameter's lower redirects the destination to another
    root. Each alias reads the original slot table, so an earlier
    alias cannot redirect a later one to an uncounted word. *)
Lemma alias_index als slots acc k base len :
  let found := fun tab key => exists off, nm_find (key_term key) tab = Some off /\ indexed base len off in
  (found acc k \/ In k (map fst als)) ->
  (forall src, In (k,src) als -> found slots src) -> found (add_alias_slots als slots acc) k.
Proof.
  intro found. revert acc. induction als as [|[x src] als IH]; intros acc Here Valid.
  - destruct Here as [H|[]]. exact H.
  - cbn [add_alias_slots]. apply IH; [|intros; apply Valid; now right].
    destruct (key_eqb k x) eqn:Eq.
    + apply term_eqb_eq,RegsProof.key_term_inj in Eq. subst x.
      destruct (Valid src (or_introl eq_refl)) as (off & At & Range). rewrite At.
      left. exists off. rewrite nm_find_add,term_eqb_refl. auto.
    + change (name_eqb (key_term k) (key_term x) = false) in Eq.
      cbn [map fst] in Here. destruct Here as [(off & At & Range)|[->|Tail]]; [|rewrite term_eqb_refl in Eq; discriminate|now right].
      left. exists off. destruct (nm_find (key_term src) slots); [rewrite nm_find_add,Eq|]; auto.
Qed.

Theorem ordinary_lower md f pl rc n : validated md -> In (IFunc f) md ->
  lower_function (module_symbols md) f = Some pl -> allocated_context (module_symbols md) f pl = Some rc ->
  In (n,P) (function_temps f) -> In n (materialized f (allocated_blocks pl)) ->
  exists off, pm_lower (allocated_placement f pl rc) n = HSlot off /\
    indexed (cx_base (rc_cx rc)) (count (entry_plan f pl)) off.
Proof.
  intros V F Lower C Member Kept.
  assert (Has : has_home (function_temps f) (materialized f (allocated_blocks pl)) n = true).
  { unfold has_home. apply andb_true_iff. split.
    - apply existsb_exists. exists n. split; [exact Kept|apply term_eqb_refl].
    - destruct (lookup n _) as [t|] eqn:Look; [|reflexivity].
      apply lookup_some_in in Look as (q & Eq & Look). apply name_eqb_true in Eq. subst q.
      rewrite (LocatedCuts.unique_class _ _ _ _ (valid_function_temps _ _ V F) Look Member). reflexivity. }
  destruct (root_prefix _ _ _ Lower) as (pre & post & Roots & Len & Suffix).
  destruct (LocatedSlots.body_root _ _ _ _ _ V F Lower Member) as [Here Valid].
  assert (Source : forall src, In (KLower (KTmp n),src) (fr_aliases (pl_frame (entry_plan f pl))) ->
    In src pre /\ ~ In src post).
  { intros src InA. specialize (Valid _ InA).
    assert (exists i, src = KLower (KStorage PoolPointer i)) as [i ->].
    { destruct (LocatedSharedCaps.origin _ _ _ _ InA) as [A|(q & A & _)];
        destruct (LocatedSharedCaps.lower_pair _ _ _ _ _ Lower A) as (i & Eq & _); now exists i. }
    change (In (KLower (KStorage PoolPointer i)) (fr_roots (pl_frame (entry_plan f pl)))) in Valid.
    rewrite Roots,in_app_iff in Valid. assert (~ In (KLower (KStorage PoolPointer i)) post).
    { intro Bad. destruct (Suffix _ Bad) as [d Eq]. discriminate. } tauto. }
  unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] names] total].
  destruct (allocate_regs _ _ _ _) as [rm|] in C; [|discriminate]. injection C as <-.
  cbn [pm_lower allocated_placement rc_cx]. unfold lower_home. rewrite Has.
  set (p := entry_plan f pl) in *. unfold build_rctx. cbn zeta.
  destruct (fold_left plain_slot _ _) as [[slots locals] used]. destruct (place_callee_saves _ _ _) as [saves bytes].
  set (base := bytes + _ + _). rewrite Roots.
  pose proof (root_offset base pre post slots 0) as Bound.
  destruct (fold_left (lower_slot _ ) _ _) as [tab size]. cbn [fst] in Bound.
  assert (Found : exists off, nm_find (key_term (KLower (KTmp n))) (add_alias_slots (fr_aliases (pl_frame p)) tab tab) = Some off /\
    indexed base (count p) off).
  { rewrite <- Len. apply alias_index.
    - destruct Here as [Direct|Alias]; [left|now right]. rewrite Roots,in_app_iff in Direct.
      assert (~ In (KLower (KTmp n)) post) as Not.
      { intro Bad. destruct (Suffix _ Bad) as [d Eq]. injection Eq as Eq. exact (not_buffer _ _ _ _ V F Member Eq). }
      apply Bound; tauto.
    - intros src A. destruct (Source src A). now apply Bound. }
  destruct Found as (off & At & Range). exists off. unfold slot. cbn [rc_cx cx_slots cx_base]. rewrite At. now split.
Qed.

(** ## From a frame word to a collector root *)

(** The compiler chooses the slot, but the loaded origin supplies
    the bounds that the collector uses. A suspended caller uses its
    saved origin, while the active frame uses the helper argument. *)

Definition visible w v origin cap := match cap with
  | Obj b | Ro b => traced_slot w v origin b
  | CNone => True
  | _ => False end.

Lemma visible_lower md f pl rc n st s v w origin o p :
  let pm := allocated_placement f pl rc in let base := cx_base (rc_cx rc) in
  validated md -> In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
  allocated_context (module_symbols md) f pl = Some rc -> In (n,P) (function_temps f) ->
  In n (materialized f (allocated_blocks pl)) -> read_temp pm st n P = Some (WPtr p) ->
  homes pm rc s st v -> linked_frame v origin (at_slot s base) o -> o <> 0 -> listed w o (word_at v o) ->
  (forall i, 0 <= i < count (entry_plan f pl) -> ordinary v (word_at v o) i) ->
  (forall d, pm_lower pm n = HSlot d -> accessible S64 (at_slot s d) v = true) ->
  visible w v origin (ptr_cap p).
Proof.
  intros pm base V F L C N Keep Read Homes Link Nonzero Listed Counts Access.
  destruct (ordinary_lower _ _ _ _ _ V F L C N Keep) as (off & Lower & i & Range & Eq).
  destruct (Homes n P (HSlot off) N (or_intror (conj eq_refl (eq_sym Lower)))) as (_ & _ & _ & Bits).
  unfold read_temp in Read. fold pm in Lower. rewrite Lower in Read.
  destruct (st (pm_home pm n)) as [[a| |]| |]; try discriminate.
  destruct (st (HSlot off)) as [| |cap]; try discriminate. injection Read as <-.
  assert (Address : at_slot s base + 16 + 8*i = at_slot s off) by (unfold at_slot,base; lia).
  destruct cap; cbn [encodes] in Bits; try contradiction; [exact I| |].
  all: cbn [ptr_cap visible]; exists (at_slot s base),o; split; [exact Link|]; split; [exact Nonzero|]; split; [exact Listed|];
    exists i; split; [exact (Counts _ Range)|]; rewrite Address; split; [exact (Access _ Lower)|exact Bits].
Qed.

(** A collection may drop an object that no frame needs. Every
    remaining demand has both its old region witness and a direct
    path from a slot that the collector visits. *)
Theorem traced_demands w md l v origin K : demands K md l ->
  (forall fr, In fr (lc_frame l :: map fst (lc_callers l)) -> forall n p,
    needed (lf_fn fr) (lf_at fr) n ->
    read_temp (lo_place (layout_of md) (lf_fn fr)) (lf_store fr) n P = Some (WPtr p) ->
    visible w v origin (ptr_cap p)) ->
  demands (fun b => K b /\ traced w K v origin (lc_mem l) b) md l.
Proof.
  intros Old Seen fr Member n p Need Read. specialize (Old fr Member n p Need Read).
  specialize (Seen fr Member n p Need Read). destruct (ptr_cap p); try exact I.
  all: destruct Old as (obj & Region & Kept); exists obj; split; [exact Region|]; split; [exact Kept|now apply direct].
Qed.
