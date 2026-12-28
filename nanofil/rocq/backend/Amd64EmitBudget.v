(** A function can run out of addressable stack space even
    with a correct register assignment. We give a source
    bound that works for every allocation, including one
    that spills every value. The proof counts slots before
    the register allocator removes unnecessary ones. *)

From Stdlib Require Import List String Bool ZArith Lia Sorting.Permutation.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Plan PlanTerm Order Fuse FrameSlots Abi Layout Regs RegsProof
  Amd64Lowering Amd64AllocatedState Amd64AllocatedPool Amd64AllocatedSpill
  Amd64AllocatedFrame Amd64AllocatedDefs Amd64AllocatedOffsets Amd64AllocatedClasses
  Amd64AllocatedChoice Amd64Survives Amd64AllocatedDestination Amd64AllocatedOverlap
  Amd64Frame Amd64Layout Amd64AllocatedLayout Amd64EmitAllocation Amd64EmitPools Amd64AllocatedCollision
  Amd64Word Amd64EmitFrame.
From Backend Require CheckRenewProof.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Space for temporaries

    Sorting can discard duplicates. Computing a range
    and allocating its slot can each introduce at most
    one record per input. The pointer pool also takes
    space in the root area. *)

Lemma sort_limit {A} cmp (xs : list A) :
  (List.length (sort cmp xs) <= List.length xs)%nat.
Proof.
  unfold sort. rewrite <- (Permutation_length (CheckRenewProof.msort_perm cmp xs)).
  generalize (msort cmp xs).
  induction l as [|x l IH]; [reflexivity|]. destruct l as [|y l]; [reflexivity|].
  change (List.length (match cmp x y with
    | Datatypes.Eq => dedup cmp (y :: l)
    | _ => x :: dedup cmp (y :: l)
    end) <= S (List.length (y :: l)))%nat.
  destruct (cmp x y); [apply le_S|apply le_n_S|apply le_n_S]; exact IH.
Qed.

Lemma mapped_length {A B} (f : A -> option B) xs ys :
  all_some f xs = Some ys -> List.length ys = List.length xs.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys Done.
  - now injection Done as <-.
  - cbn [all_some] in Done. destruct (f x); [|discriminate].
    destruct (all_some f xs) as [tail|]; [|discriminate].
    injection Done as <-. cbn [List.length]. now rewrite (IH tail eq_refl).
Qed.

Lemma range_limit ps bs temps rs :
  temp_ranges ps bs temps = Some rs ->
  (List.length rs <= List.length temps)%nat.
Proof.
  unfold temp_ranges. destruct (Liveness.temp_liveness bs); [|discriminate].
  destruct (all_some _ temps) as [ranges|] eqn:Ranges; [|discriminate].
  intro Done. injection Done as <-.
  rewrite <- (mapped_length _ _ _ Ranges). apply sort_limit.
Qed.

Lemma one_more_slot slots start stop n :
  let '(_,next,_) := reuse_slot slots start stop n in n <= next <= n + 1.
Proof.
  induction slots as [|[i e] slots IH].
  - cbn [reuse_slot]. lia.
  - cbn [reuse_slot]. destruct (e <? start); [lia|].
    destruct (reuse_slot slots start stop n) as [[ss m] j]. exact IH.
Qed.

Definition pool_counts sc pt wd n :=
  0 <= sc /\ 0 <= pt /\ 0 <= wd /\ sc + pt + wd <= n.

Definition pool_usage (st : pool_state * pool_state * pool_state * list (name * (pool * Z))) n :=
  let '(sc,pt,wd,_) := st in pool_counts (snd sc) (snd pt) (snd wd) n.

Lemma count_steps step :
  (forall st r n, pool_usage st n -> pool_usage (step st r) (n + 1)) ->
  forall (rs : list range) st n,
    pool_usage st n -> pool_usage (fold_left step rs st) (n + Zlength rs).
Proof.
  intros Next rs. induction rs as [|r rs IH]; intros st n Bound.
  - rewrite Zlength_nil, Z.add_0_r. exact Bound.
  - rewrite Zlength_cons. replace (n + Z.succ (Zlength rs)) with (n + 1 + Zlength rs) by lia.
    apply IH. now apply Next.
Qed.

Theorem slots_limit rs :
  let sl := allocate rs in
  pool_counts (sl_scalars sl) (sl_pointers sl) (sl_wides sl) (Zlength rs).
Proof.
  unfold allocate.
  match goal with
  | |- context[fold_left ?step rs ?init] =>
      pose proof (count_steps step) as Bound
  end.
  match type of Bound with ?Hyp -> _ => assert (Next : Hyp) end.
  { intros [[[sc pt] wd] acc] [start stop p m] n Counts.
    cbn [rg_pool rg_start rg_stop rg_name]. destruct p.
    - pose proof (one_more_slot (fst sc) start stop (snd sc)) as Cost.
      destruct (reuse_slot (fst sc) start stop (snd sc)) as [[ss used] i].
      cbn [pool_usage snd] in *. unfold pool_counts in *. lia.
    - pose proof (one_more_slot (fst pt) start stop (snd pt)) as Cost.
      destruct (reuse_slot (fst pt) start stop (snd pt)) as [[ss used] i].
      cbn [pool_usage snd] in *. unfold pool_counts in *. lia.
    - pose proof (one_more_slot (fst wd) start stop (snd wd)) as Cost.
      destruct (reuse_slot (fst wd) start stop (snd wd)) as [[ss used] i].
      cbn [pool_usage snd] in *. unfold pool_counts in *. lia. }
  specialize (Bound Next rs (([],0),([],0),([],0),[]) 0).
  assert (Empty : pool_usage (([],0),([],0),([],0),[]) 0).
  { cbn [pool_usage snd]. unfold pool_counts. lia. }
  specialize (Bound Empty). rewrite Z.add_0_l in Bound.
  destruct (fold_left _ rs _) as [[[sc pt] wd] acc]. exact Bound.
Qed.


(** ## Space for the frame

    Each ordinary key takes at most sixteen bytes.
    The frame also contains a word per root and room
    for the saved registers. We charge the full rounding
    allowance even when the frame already ends on a
    sixteen-byte boundary. *)

Definition ordinary_key k :=
  match k with KLocal _ _ => False | _ => True end.

Lemma plain_limit ks slots locals off :
  Forall ordinary_key ks ->
  snd (fold_left plain_slot ks (slots,locals,off)) <= off + 16 * Zlength ks.
Proof.
  revert slots locals off. induction ks as [|k ks IH]; intros slots locals off Ordinary.
  - rewrite Zlength_nil. cbn [fold_left snd]. lia.
  - inversion Ordinary as [|? ? Small Tail]; subst.
    rewrite Zlength_cons. cbn [fold_left].
    destruct k; try contradiction; try destruct p;
      cbn [plain_slot]; unfold eight, sixteen;
      match goal with
      | |- snd (fold_left _ ks (?s,?l,?next)) <= _ => specialize (IH s l next Tail)
      end; lia.
Qed.

Lemma used_limit rm : (List.length (used_regs rm) <= 5)%nat.
Proof.
  unfold used_regs. rewrite collect_used_cs_acc_eq. cbn [rev app].
  apply filter_length_le.
Qed.

Definition frame_cost fr := 16 * Zlength (fr_plain fr) + 8 * Zlength (fr_roots fr) + 71.

Definition short_frame rc := cx_size (rc_cx rc) <= 2147483647.

Lemma round_budget base : round16 base <= base + 15.
Proof.
  unfold round16, fifteen, sixteen.
  pose proof (Z.div_mod (base + 15) 16 ltac:(lia)).
  pose proof (Z.mod_pos_bound (base + 15) 16 ltac:(lia)). lia.
Qed.

Theorem layout_budget pl names cm rm :
  Forall ordinary_key (fr_plain (pl_frame pl)) ->
  cx_size (rc_cx (build_rctx pl names cm rm)) <= frame_cost (pl_frame pl).
Proof.
  intro Small.
  set (regs := build_name_reg_map names O rm nm_empty).
  set (plain := rplain_keys regs (pl_frame pl)).
  assert (Kept : Forall ordinary_key plain).
  { unfold plain, rplain_keys. rewrite Forall_forall in *.
    intros k Member. apply Small. now apply filter_In in Member. }
  assert (Fewer : Zlength plain <= Zlength (fr_plain (pl_frame pl))).
  { rewrite !Zlength_correct. apply Nat2Z.inj_le. apply filter_length_le. }
  pose proof (plain_limit _ nm_empty nm_empty 0 Kept) as Limit.
  unfold build_rctx. fold regs plain.
  destruct (fold_left plain_slot plain (nm_empty,nm_empty,0))
    as [[slots locals] used] eqn:Place.
  cbn [snd] in Limit.
  rewrite place_callee_saves_spec. fold (used_regs rm).
  destruct (fold_left (lower_slot _) _ _) as [all count].
  cbn [rc_cx cx_size]. eapply Z.le_trans; [apply round_budget|].
  pose proof (used_limit rm). unfold sixteen, eight, frame_cost. lia.
Qed.

Lemma short_offset rc n d :
  frame_ready rc n -> short_frame rc -> frame_word (rc_cx rc) d ->
  fits_signed S32 (-d) = true.
Proof.
  intros Ready Fits [Bounds _]. pose proof (base_bounds _ _ Ready).
  apply fits_signed_iff. change (-2147483648 <= -d < 2147483648).
  unfold short_frame in Fits. lia.
Qed.


(** ## The storage plan

    The planner groups spills by class when the function
    has no setjmp sites. We can bound the combined cost
    from the definitions, before the planner has run. *)

Lemma ordinary_storage pool n : Forall ordinary_key (storage_keys pool n).
Proof.
  unfold storage_keys. rewrite Forall_forall. intros k Hit.
  apply in_map_iff in Hit as (i & <- & _). exact I.
Qed.

Lemma storage_cost pool n :
  0 <= n -> Zlength (storage_keys pool n) = n.
Proof.
  intro Pos. unfold storage_keys.
  rewrite Zlength_correct, length_map, length_seq. now apply Z2Nat.id.
Qed.

Lemma size_append {A} (xs ys : list A) :
  Zlength (xs ++ ys) = Zlength xs + Zlength ys.
Proof. now rewrite !Zlength_correct, length_app, Nat2Z.inj_add. Qed.

Lemma storage_limit ps bs temps keys roots aliases :
  temp_storage [] ps bs temps = Some (keys,roots,aliases) ->
  Forall ordinary_key keys /\
  Zlength keys <= Zlength temps /\ Zlength roots <= Zlength temps.
Proof.
  cbn [temp_storage]. unfold temp_slots.
  destruct (temp_ranges ps bs temps) as [rs|] eqn:Ranges; [|discriminate].
  intro Done. injection Done as <- <- <-.
  split.
  - rewrite !Forall_app. repeat split; apply ordinary_storage.
  - pose proof (slots_limit rs) as Bounds.
    assert (Fewer : Zlength rs <= Zlength temps).
    { rewrite !Zlength_correct. apply Nat2Z.inj_le. exact (range_limit _ _ _ _ Ranges). }
    destruct (allocate rs) as [pairs sc pt wd].
    cbn [sl_scalars sl_pointers sl_wides] in *.
    unfold pool_counts in Bounds.
    rewrite !size_append, (storage_cost _ sc), (storage_cost _ pt), (storage_cost _ wd) by lia.
    replace (Zlength (map KLower (storage_keys PoolPointer pt)))
      with (Zlength (storage_keys PoolPointer pt)) by now rewrite !Zlength_correct, length_map.
    rewrite storage_cost by lia. lia.
Qed.
