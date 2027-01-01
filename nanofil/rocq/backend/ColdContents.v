(** A cold table need not be a collector root. Its storage belongs to
    a live global, so a fresh allocation cannot take it. A store can
    change one of its bytes only through a writable [[capability]] for
    the table itself, provided no other object covers that byte. *)
From Stdlib Require Import List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Runtime Ops Semantics Machine
  Steps Identity ExternalCalls ExternalMachine.
From Backend Require Import Amd64Word Amd64Memory Amd64Published OpenIR SelectLocalFrame
  FrozenCold ColdPublication.
Import ListNotations.
Local Open Scope Z_scope.

Definition live_global m b r := object_region b (m_regions m) = Some r /\
  r_kind r = GlobalData /\ r_life r = Live.
Definition cell m p x := exclusive m (global_id p) x /\
  exists r, live_global m (global_id p) r /\ p <= x < r_end r.
Definition same m t x := m_bytes t x = m_bytes m x /\ m_aux t x = m_aux m x /\
  (x mod 8 = 0 -> atomic_address t x = atomic_address m x).
Definition preserves p m t := (forall b r, live_global m b r -> live_global t b r) /\
  forall x, cell m p x -> cell t p x /\ same m t x.

Lemma refl p m : preserves p m m.
Proof. split; [auto|]. intros x C. split; [exact C|]. repeat split. Qed.
Lemma compose p m u t : preserves p m u -> preserves p u t -> preserves p m t.
Proof.
  intros [A B] [C D]. split; [auto|]. intros x X.
  destruct (B x X) as [Y [I [J K]]]. destruct (D x Y) as [Z [L [M N]]].
  split; [exact Z|]. unfold same. split; [congruence|]. split; [congruence|].
  intro Al. now rewrite N,K.
Qed.

Lemma local_rows p m t : region_step m t ->
  (forall b r, live_global m b r -> object_region b (m_regions t) = Some r) ->
  (forall x, cell m p x -> same m t x) -> preserves p m t.
Proof.
  intros Rows Keep Same. split.
  - intros b r G. split; [now apply Keep|exact (proj2 G)].
  - intros x C. split; [|now apply Same]. destruct C as [[_ Only] (r & G & X)].
    pose proof (Keep _ _ G) as At. split.
    + split; [now exists (global_id p),r|]. intros d obj F Y.
      destruct (Rows _ _ F) as (old & O & [->|[_ ->]]); [eapply Only; eassumption|].
      cbn [r_end] in Y. lia.
    + exists r. split; [split; [exact At|exact (proj2 G)]|exact X].
Qed.

Lemma write p m t : m_regions t = m_regions m ->
  (forall x, cell m p x -> same m t x) -> preserves p m t.
Proof.
  intros E. apply local_rows; [intros b r F; rewrite E in F; exists r; auto|].
  intros b r [F _]. now rewrite E.
Qed.

(** No root or permission premise enters the allocation proof. A
    collision with a live global would require retiring a non-heap object. *)
Lemma grant p m q b : fresh m q b -> preserves p m (allocated m q b).
Proof.
  intros (_ & _ & _ & Safe).
  assert (Keep : forall d r, live_global m d r -> live_global (allocated m q b) d r).
  { intros d r [F [G L]]. split; [|auto]. rewrite (lookup_old _ _ _ _ _ F).
    unfold retire,victim. rewrite G. now destruct (req_kind q). }
  split; [exact Keep|]. intros x [[_ Only] (r & G & X)].
  assert (Out : (b <=? x) && (x <? b + req_extent q) = false).
  { destruct (_ && _) eqn:E; [|reflexivity]. rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E.
    destruct G as (F & Kind & Life). specialize (Safe _ _ F Life).
    assert (Hit : collision q b r = true).
    { unfold collision,r_base. rewrite (object_region_base _ _ _ F),orb_true_iff,andb_true_iff,!Z.ltb_lt.
      change (addr (global_id p)) with p. lia. }
    specialize (Safe Hit). unfold victim in Safe. rewrite Kind in Safe. destruct (req_kind q); discriminate. }
  split.
  - split; [|exists r; auto]. split; [exists (global_id p),r; split; [exact (proj1 (Keep _ _ G))|exact X]|].
    intros d obj F Y. cbn [allocated m_regions object_region r_id] in F.
    destruct (oid_eqb _ _) eqn:E.
    + apply oid_eqb_eq in E. subst d. injection F as <-. cbn [addr new_id r_end] in Y.
      rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge in Out. lia.
    + rewrite lookup_retire in F. destruct (object_region d _) as [old|] eqn:O; [|discriminate].
      injection F as <-. unfold retire in Y. destruct (victim _ _ _); [|eapply Only; eassumption].
      cbn [r_end] in Y. unfold r_base in Y. rewrite (object_region_base _ _ _ O) in Y. lia.
  - unfold same. cbn [allocated m_bytes m_aux atomic_address]. rewrite Out. auto.
Qed.

Lemma snapshot xs a m x : ~ a <= x < a+8*Z.of_nat (length xs) ->
  same m (snapshot_values xs a m) x.
Proof.
  revert m a. induction xs as [|v xs IH]; intros m a N; [repeat split|].
  cbn [length] in N. assert (Off : (a <=? x) && (x <? a+8) = false)
    by (rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge; lia).
  assert (Ne : (x =? a) = false) by (apply Z.eqb_neq; lia).
  destruct v; cbn [snapshot_values];
    match goal with |- same _ (snapshot_values _ _ ?u) _ => specialize (IH u (a+8) ltac:(lia)) end;
    unfold same in *; cbn [store_aux store_bytes m_bytes m_aux atomic_address] in *;
    rewrite ?Off,?Ne in *; auto.
Qed.

Lemma snapshot_grant p m xs b : let q := heap_req 16 (8*Z.of_nat (length xs)) in
  fresh m q b -> preserves p m (snapshot_values xs b (allocated m q b)).
Proof.
  intros q Fresh. eapply compose; [exact (grant p _ _ _ Fresh)|].
  apply write; [apply snapshot_values_regions|]. intros x [[_ Only] (r & [F [Kind Life]] & X)].
  apply snapshot. intro Range.
  assert (New : object_region (new_id m b) (m_regions (allocated m q b)) =
      Some (mkRegion (new_id m b) (b+req_extent q) Heap Live)).
  { cbn [allocated m_regions object_region r_id]. now rewrite oid_eqb_refl. }
  pose proof (heap_req_extent 16 (8*Z.of_nat (length xs))) as Size. fold q in Size.
  assert (E : new_id m b = global_id p) by (eapply Only; [exact New|cbn [r_end addr new_id]; lia]).
  rewrite E,F in New. inversion New. subst. discriminate.
Qed.

(** Returning invalidates only stack objects. A successful free can
    empty a heap object, but neither transition can end a global. *)
Lemma release p m d r rs : object_region d (m_regions m) = Some r ->
  r_kind r <> GlobalData -> r_life r = Live ->
  replace_region d (mkRegion d (addr d) (r_kind r) Freed) (m_regions m) = Some rs ->
  preserves p m (mkMem (m_bytes m) rs (m_aux m) (atomic_address m)).
Proof.
  intros F Kind Life E. apply local_rows.
  - intros b obj. cbn [m_regions]. rewrite (object_region_replace _ _ _ _ b E eq_refl).
    destruct (oid_eqb b d) eqn:B.
    + apply oid_eqb_eq in B. subst b. intros [= <-]. exists r. auto.
    + intro H. exists obj. auto.
  - intros b obj [H [G _]]. cbn [m_regions]. rewrite (object_region_replace _ _ _ _ b E eq_refl).
    destruct (oid_eqb b d) eqn:B; [apply oid_eqb_eq in B; congruence|exact H].
  - intros x _. repeat split.
Qed.

Lemma freed p x m res t : free_res x m = Some (res,t) -> preserves p m t.
Proof.
  intro Free. destruct (free_res_frees _ _ _ _ Free) as [->|(d & r & F & K & L & R & B & A)]; [apply refl|].
  assert (Atomic : atomic_address t = atomic_address m).
  { unfold free_res,cap_free_res,object_free_res in Free. cases Free; inversion Free; reflexivity. }
  destruct t as [bytes rs aux atomic]. cbn [m_regions m_aux m_bytes atomic_address] in *. subst.
  eapply release; [exact F|congruence|exact L|now rewrite K].
Qed.

Lemma cleanup p ls m t : invalidate_locals ls m = Some t -> preserves p m t.
Proof.
  unfold invalidate_locals. revert m. induction ls as [|[x [d|]] ls IH]; intros m E.
  - injection E as <-. apply refl.
  - cbn [fold_left snd] in E. cases E.
    all: try solve [eapply compose; [eapply release; [eassumption|congruence|eassumption|
      match goal with H : r_kind _ = Stack |- _ => rewrite H; eassumption end]|apply IH; exact E]].
    all: clear IH; induction ls; [discriminate|exact (IHls E)].
  - now apply IH.
Qed.

(** Checked stores must pass a write check at their destination. A
    read-only alias is harmless, even if it points into the table. *)
Lemma outside p m x a c n al : cell m p x -> c <> Obj (global_id p) ->
  access_res m a c n Write al = Some ok -> ~ a <= x < a+n.
Proof. intros [Ex _] No H In. apply No. exact (write_owner _ _ _ _ _ _ _ Ex H In). Qed.

Lemma stored p w m a c x r t : c <> Obj (global_id p) ->
  store_res w m a c x = Some (r,t) -> preserves p m t.
Proof.
  intros No E. apply write; [eapply Identity.store_res_regions; eassumption|]. intros i C.
  destruct w,x; cbn [store_res] in E; try discriminate;
    destruct (access_res _ _ _ _ _ _) as [[[]| |]|] eqn:H; try discriminate;
    injection E as <- <-; try solve [repeat split].
  all: pose proof (outside _ _ _ _ _ _ _ C No H) as Out;
    unfold same; cbn [store_aux store_bytes m_bytes m_aux atomic_address];
    destruct (_ && _) eqn:B; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in B; tauto|]; try solve [repeat split].
  cbn [width_bytes] in Out. destruct (Z.eqb_spec i a); [lia|repeat split].
Qed.

Lemma pointer p m a c v es t : c <> Obj (global_id p) ->
  access_res m a c 8 Write 8 = Some ok -> pointer_store_effects a v m es = Some t -> preserves p m t.
Proof.
  intros No H E. apply write; [eapply pointer_store_effects_regions; eassumption|]. intros i C.
  pose proof (outside _ _ _ _ _ _ _ C No H) as Out.
  assert (Off : (a <=? i) && (i <? a+8) = false) by (rewrite andb_false_iff,Z.leb_gt,Z.ltb_ge; lia).
  assert (Ne : (i =? a) = false) by (apply Z.eqb_neq; lia).
  clear C No H Out. unfold pointer_store_effects in E. revert m E.
  induction es as [|op es IH]; intros m E; [injection E as <-; repeat split|].
  cbn [fold_left] in E. destruct op; cbn [pointer_store_effect] in E;
    try solve [specialize (IH _ E); unfold same in *;
      cbn [store_aux store_atomic store_bytes m_aux m_bytes atomic_address] in IH; rewrite ?Ne,?Off in IH; exact IH].
  all: clear IH; induction es; [discriminate|exact (IHes E)].
Qed.

Lemma cas p kind k m a c e n r t : c <> Obj (global_id p) ->
  cas_res kind k m a c e n = Some (r,t) -> preserves p m t.
Proof.
  intros No E. unfold cas_res in E. destruct (access_res _ _ _ _ _ _) as [[[]| |]|] eqn:H;
    try discriminate; try solve [injection E as <- <-; apply refl].
  cases E; injection E as <- <-; try apply refl.
  all: apply write; [reflexivity|]; intros i C; pose proof (outside _ _ _ _ _ _ _ C No H) as Out;
    unfold same; cbn [store_atomic store_bytes m_bytes m_aux atomic_address cas_bytes] in *;
    destruct (_ && _) eqn:B; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in B; tauto|]; try solve [repeat split].
  destruct (Z.eqb_spec i a); [lia|repeat split].
Qed.

Lemma cursor p k v m r t : ptr_cap v <> Obj (global_id p) ->
  va_arg_res k v m = Some (r,t) -> preserves p m t.
Proof.
  intros No E. unfold va_arg_res in E. cases E; injection E as <- <-;
    first [apply refl|eapply stored; eassumption].
Qed.

(** Only the first operand of these three operations can direct a
    write. The remaining instructions either read memory or leave it alone. *)
Definition destination p o xs := match o,xs with
  | (RawCas _ _ | VaArg | Setjmp _),WPtr v::_ => ptr_cap v <> Obj (global_id p)
  | _,_ => True end.
Lemma operation p o k xs m r t : destination p o xs ->
  op_res o k xs m = Some (OpRes r t) -> preserves p m t.
Proof.
  intros Guard E. destruct o; unfold op_res,op_res_int,float_integer in E; cases E;
    inversion E; subst; try apply refl.
  all: cbn [destination] in Guard;
    match goal with H : _ = Some ?pair |- preserves _ _ (snd ?pair) =>
      destruct pair; cbn [snd]; first [eapply stored; eassumption|eapply cursor; eassumption|eapply cas; eassumption] end.
Qed.

Definition guarded p ge fr i := match i with
  | RawStore _ _ _ a | RawStorePointer _ _ a _ => forall v,
    value_x ge (fr_env fr) A a = Some (WPtr v) -> ptr_cap v <> Obj (global_id p)
  | Let _ k o args => forall cs xs, op_arg_classes o k = Some cs ->
    map2_option (value_x ge (fr_env fr)) cs args = Some xs -> destination p o xs
  | _ => True end.
Definition guard p ge c := forall l i rest j, fr_at (c_frame c) = Exec l (i::rest) j ->
  guarded p ge (c_frame c) i.

Lemma instruction p ge fr m i e ls t : ge_free ge = free_res -> guarded p ge fr i ->
  inst_step ge fr m i = Some (IContinue e ls t) -> preserves p m t.
Proof.
  intros Free Guard H. destruct i.
  1: destruct (special_let o) eqn:Es;
    [destruct o; try discriminate Es|rewrite (inst_step_let _ _ _ _ _ _ _ Es) in H].
  all: unfold inst_step,external_call,indirect_free,free_return,bind_res,store_out in H;
    rewrite ?Free in H; cases H; inversion H; subst; try apply refl; cbn [guarded] in Guard.
  all: first [eapply freed; eassumption|eapply operation; [eapply Guard|]; eassumption|
    eapply stored; [eapply Guard|]; eassumption|
    match goal with C : access_res _ _ _ _ _ _ = Some (RVal ?u) |- _ =>
      destruct u; eapply pointer; [eapply Guard| |]; eassumption end].
Qed.

Lemma returned p c o d : return_step c o = Next d -> preserves p (c_mem c) (c_mem d).
Proof.
  intro H. unfold return_step in H. apply or_stuck_next in H.
  cases H; inversion H; subst; cbn [c_mem]; eapply cleanup; eassumption.
Qed.
Lemma jump p ge c l j d : jump_step ge c l j = Next d -> preserves p (c_mem c) (c_mem d).
Proof.
  intro H. unfold jump_step,edge_step in H. cases H; unstuck H.
  all: first [eapply returned; eassumption|inversion H; subst; first [apply refl|eapply returned; eassumption]].
Qed.
Lemma ordinary p ge c d : ge_free ge = free_res -> guard p ge c ->
  step ge c = Next d -> preserves p (c_mem c) (c_mem d).
Proof.
  intros Free Guard H. unfold step,inst_next in H. cases H; unstuck H.
  all: first [eapply jump; eassumption|inversion H; subst; cbn [c_mem]; try apply refl].
  all: match goal with E : doomed_result _ _ _ _ _ = Some ?od, Hc : fst ?od = IContinue _ _ _ |- _ =>
    destruct (doomed_result_out _ _ _ _ _ _ E) as [Ho|[(e' & l' & Ho)|(o' & Ho)]];
    rewrite Ho in Hc; try discriminate Hc; [subst; eapply instruction; [exact Free|eapply Guard|]; eassumption|
      inversion Hc; subst; apply refl] end.
Qed.

Lemma allocating ge fr m i q k b : inst_step ge fr m i = Some (IFresh q k) ->
  snd (k b) = allocated m q b.
Proof.
  intro H. destruct (inst_step_fresh_shape _ _ _ _ _ _ H) as [(d & c & al & args & -> & _)|(x & size & -> & _)].
  - rewrite (inst_step_let _ _ _ _ _ (Alloc al) _ eq_refl) in H.
    unfold bind_res in H. cases H. inversion H; subst.
    match goal with E : op_res _ _ _ _ = Some (OpAlloc _ _) |- _ =>
      unfold op_res,op_res_int in E; cases E; inversion E; subst; reflexivity end.
  - unfold inst_step in H. cases H; inversion H; subst; reflexivity.
Qed.

Theorem core p ge c d : ge_free ge = free_res -> guard p ge c ->
  step_rel ge c d -> preserves p (c_mem c) (c_mem d).
Proof.
  intros Free Guard Step. destruct Step as [c d H|c q k b H B]; [eapply ordinary; eassumption|].
  unfold step,inst_next in H. cases H; unstuck H;
    try (exfalso; exact (jump_step_not_fresh _ _ _ _ _ _ H)).
  all: injection H as Hq Hk; subst q k.
  - match goal with A : fr_at _ = Snapshot ?xs _ |- _ => exact (snapshot_grant p _ xs b B) end.
  - match goal with E : doomed_result _ _ _ _ _ = Some ?od, Hc : fst ?od = IFresh _ _ |- _ =>
      destruct (doomed_result_out _ _ _ _ _ _ E) as [Ho|[(e' & l' & Ho)|(o' & Ho)]];
      rewrite Ho in Hc; try discriminate Hc end.
    subst. match goal with E : inst_step _ _ _ _ = Some (IFresh _ ?h) |- _ =>
      pose proof (allocating _ _ _ _ _ _ b E) as R; destruct (h b) as [[e ls] m]; cbn [snd] in R;
      subst m; exact (grant p _ _ _ B) end.
Qed.
