(** A load can reuse an earlier bounds [[check]] if the machine still
    holds the address and [[lower]] that passed it. We follow both
    values until an instruction replaces one or calls a helper. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Walk Dominance.
From Nanofil Require Evidence.
From Backend Require Import Plan Regs Located LocatedAllocation LocatedLive LocatedNeed SelectDriver
  SelectHomes Amd64NativeHeap Amd64Word Amd64Machine Amd64Memory.
Import ListNotations.
Local Open Scope Z_scope.

Definition avoids pm h d := negb (same_home h (pm_home pm d) || same_home h (pm_lower pm d)).

(** A [[flight]] can give a new address the same [[lower]]. When both
    pointers share the slot, the instruction writes back the very
    capability it just read. *)
Definition copies_lower pm h i := match i with
  | Flight d _ _ (LowerOf (Tmp src)) =>
      same_home h (pm_lower pm src) && same_home h (pm_lower pm d) && negb (same_home h (pm_home pm d))
  | _ => false end.

Definition passes pm p q i := evidence_preserving i &&
  match inst_call i with
  | RCallNone => forallb (fun dk => let d := fst dk in
      avoids pm (pm_home pm p) d && (avoids pm (pm_lower pm p) d || copies_lower pm (pm_lower pm p) i) &&
      avoids pm (pm_home pm q) d)
      (inst_temp_defs i)
  | _ => false end.

Definition seed_op o := match o with
  | Check _ _ _ _ | Renew _ _ _ _ | RenewHull _ _ _ _
  | HalfCheck _ _ _ _ _ => true
  | _ => false end.

Definition starts_check p q i := match i, Evidence.check_fact i with
  | Let d A o _, Some fa => seed_op o && name_eqb q d && value_eqb (Tmp p) (f_p fa) && (f_lo fa <? f_hi fa)
  | _,_ => false end.

Lemma seed_call p q i : starts_check p q i = true -> inst_call i = RCallNone.
Proof.
  unfold starts_check. destruct i; try discriminate. destruct k; try discriminate.
  destruct (Evidence.check_fact _) as [fa|]; [|discriminate].
  rewrite !andb_true_iff. intros [[[Op _] _] _]. destruct o; discriminate || reflexivity.
Qed.

Fixpoint checked_since pm p q incoming revpre := match revpre with
  | [] => incoming
  | i::rest => starts_check p q i || (passes pm p q i && checked_since pm p q incoming rest)
  end.

Definition points_to l b := existsb (fun t => name_eqb (edge_label t) l) (jump_targets (b_jump b)).

Definition away pm p q h := negb (same_home h (pm_home pm p) ||
  same_home h (pm_lower pm p) || same_home h (pm_home pm q)).

(** A [[phi]] can overwrite a dead pointer even if it defines a different
    name. We check both cells of each pointer destination against the
    address, its lower and the checked temporary. *)
Definition carries pm p q ph := match ph with Phi d k _ =>
  negb (name_eqb d p || name_eqb d q) && away pm p q (pm_home pm d) &&
    match k with P => away pm p q (pm_lower pm d) | _ => true end end.

Definition share width (rest : list block) := match rest with
  | [] => width
  | _ => Nat.div width (S (length rest)) end.

(** Every path into a join must carry the same check. A [[poll]] ends
    the search because the collector can reclaim the object. We divide
    the search budget among predecessors so that a chain of diamonds
    cannot make us visit exponentially many paths. *)
Fixpoint incoming fuel width pm f l p q := match fuel with
  | O => false
  | S n =>
  match fn_blocks f, find_block l (fn_blocks f), filter (points_to l) (fn_blocks f) with
  | first::_, Some b, prev::rest =>
    let budget := share width rest in
    negb (name_eqb (b_label first) l) && negb (Nat.eqb budget 0) && forallb (carries pm p q) (b_phis b) &&
    forallb (fun x => negb (polls_into f (b_label x) l) &&
      (checked_since pm p q false (rev (b_insts x)) ||
       (checked_since pm p q true (rev (b_insts x)) && incoming n budget pm f (b_label x) p q))) (prev::rest)
  | _,_,_ => false
  end end.

Definition incoming_check pm f l p q := let n := length (fn_blocks f) in incoming n n pm f l p q.

Definition window pm f pt p q := match pt with
  | Snapshot _ _ => False
  | Enter l _ => incoming_check pm f l p q = true
  | Exec l tail _ => exists b pre, find_block l (fn_blocks f) = Some b /\
    b_insts b = pre ++ tail /\ checked_since pm p q (incoming_check pm f l p q) (rev pre) = true
  end.

Definition forward_window md fr p q ptr :=
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  window pm f (lf_at fr) p q /\ In (p,P) (function_temps f) /\ In (q,A) (function_temps f) /\
  pm_home pm p <> HGhost q false /\ (exists d, pm_lower pm p = HSlot d) /\
  pm_home pm q = HGhost q false /\ read_temp pm (lf_store fr) q A = Some (WPtr ptr).

Definition forward_roots md (K : Z -> Prop) ro l u :=
  let pm := lo_place (layout_of md) (lf_fn (lc_frame l)) in
  forall p q ptr, forward_window md (lc_frame l) p q ptr ->
    forall d, pm_lower pm p = HSlot d ->
    let b := read_at S64 (bytes u) (get_reg S64 RBP u - d) in
    K b /\ native_root (lc_mem l) ro b (ptr_cap ptr) /\
    exists a n r al, 0 < n /\ access_res (lc_mem l) a (ptr_cap ptr) n r al = Some ok.

(** We keep the address through the jump so that a successor can
    reuse the check even when the pointer itself is dead. *)
Definition forward_homes md l :=
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  forall p q ptr, forward_window md fr p q ptr ->
    read_temp pm (lf_store fr) p P = Some (WPtr ptr).

Lemma before_window pm f l tail j p q i D : ready f D (Exec l (i::tail) j) ->
  window pm f (Exec l tail j) p q ->
  starts_check p q i = true \/ (passes pm p q i = true /\ window pm f (Exec l (i::tail) j) p q).
Proof.
  intros R (b & pre & B & Body & Checked).
  inversion R as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
  rewrite B in Found. injection Found as <-.
  assert (Split : b_insts b = firstn k (b_insts b) ++ i::tail) by now rewrite <- Suffix,firstn_skipn.
  assert (Prefix : pre = firstn k (b_insts b) ++ [i]).
  { apply app_inv_tail with (l:=tail). rewrite <- app_assoc. exact (eq_trans (eq_sym Body) Split). }
  rewrite Prefix,rev_app_distr in Checked. cbn [rev app checked_since] in Checked.
  apply orb_true_iff in Checked as [H|H]; [now left|]. apply andb_true_iff in H as [Keep Prev].
  right. split; [exact Keep|]. exists b,(firstn k (b_insts b)). auto.
Qed.

Definition vacant f pt := forall pm p q, ~ window pm f pt p q.

Lemma incoming_more n width more pm f l p q : (width <= more)%nat ->
  incoming n width pm f l p q = true -> incoming (S n) more pm f l p q = true.
Proof.
  revert l width more. induction n as [|n IH]; intros l width more Le; [discriminate|].
  cbn [incoming] in IH |- *. destruct (fn_blocks f) as [|a bs]; [discriminate|].
  destruct (find_block _ _) as [b|]; [|discriminate].
  destruct (filter _ _) as [|prev rest]; [discriminate|].
  assert (Grow : (share width rest <= share more rest)%nat).
  { unfold share. destruct rest; [exact Le|now apply Nat.Div0.div_le_mono]. }
  rewrite !andb_true_iff,!negb_true_iff,!Nat.eqb_neq,!forallb_forall.
  intros [[[First Positive] Phis] All]. repeat split; try assumption; try lia.
  intros x Member. specialize (All x Member). rewrite !andb_true_iff,!orb_true_iff,!andb_true_iff in All |- *.
  specialize (IH (b_label x) _ _ Grow). tauto.
Qed.

Lemma incoming_facts pm f l p q : incoming_check pm f l p q = true ->
  (forall first bs, fn_blocks f = first::bs -> b_label first <> l) /\
  (forall b, find_block l (fn_blocks f) = Some b -> forallb (carries pm p q) (b_phis b) = true) /\
  (forall prev t, In prev (fn_blocks f) -> In t (jump_targets (b_jump prev)) -> edge_label t = l ->
    polls_into f (b_label prev) l = false /\
    checked_since pm p q (incoming_check pm f (b_label prev) p q) (rev (b_insts prev)) = true).
Proof.
  unfold incoming_check. remember (length (fn_blocks f)) as fuel. clear Heqfuel.
  destruct fuel as [|n]; [discriminate|]. intro Test. cbn [incoming] in Test. revert Test.
  destruct (fn_blocks f) as [|a bs]; [discriminate|].
  destruct (find_block _ _) as [b|]; [|discriminate].
  destruct (filter _ _) as [|prev rest] eqn:Only; [discriminate|].
  rewrite !andb_true_iff,!negb_true_iff.
  intros [[[First _] Phis] All]. split; [intros x xs Eq; injection Eq as <- <-; now apply name_eqb_false|].
  split; [intros x Eq; now injection Eq as <- |]. intros x t Member Edge Label.
  assert (Hit : In x (filter (points_to l) (a::bs))).
  { apply filter_In. split; [exact Member|]. apply existsb_exists. exists t. split; [exact Edge|now apply name_eqb_true]. }
  rewrite Only in Hit. apply forallb_forall with (x:=x) in All; [|exact Hit].
  apply andb_true_iff in All as [Poll Check]. split; [now apply negb_true_iff|].
  apply orb_true_iff in Check as [Seed|Carry].
  - revert Seed. generalize (rev (b_insts x)). intros xs. induction xs as [|i xs IH]; [discriminate|].
    cbn [checked_since]. destruct (starts_check p q i); [reflexivity|]. rewrite !orb_false_l,!andb_true_iff. tauto.
  - apply andb_true_iff in Carry as [Check Earlier].
    assert (Le : (share (S n) rest <= S n)%nat).
    { unfold share. destruct rest; [lia|apply Nat.Div0.div_le_upper_bound; nia]. }
    now rewrite (incoming_more _ _ _ _ _ _ _ _ Le Earlier).
Qed.

Lemma no_poll pm f l p q from : incoming_check pm f l p q = true -> polls_into f from l = false.
Proof.
  intros Test. destruct (polls_into f from l) eqn:Polled; [|reflexivity]. pose proof Polled as Look.
  unfold polls_into in Look. destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
  destruct (find_block_in _ _ _ Found) as [Member <-]. apply existsb_exists in Look as ([dst|dst] & Edge & Eq); [discriminate|].
  destruct (proj2 (proj2 (incoming_facts _ _ _ _ _ Test)) b (Poll dst) Member Edge (proj1 (name_eqb_true _ _) Eq)). congruence.
Qed.

Lemma arrival f b bs pred : fn_blocks f = b::bs -> vacant f (Enter (b_label b) pred).
Proof. intros Blocks pm p q Test. exact (proj1 (incoming_facts _ _ _ _ _ Test) b bs Blocks eq_refl). Qed.

Lemma skip_markers pm p q start xs pre : Fuse.prepared_insts xs = [] ->
  checked_since pm p q start (rev xs ++ pre) = checked_since pm p q start pre.
Proof.
  revert pre. induction xs as [|i xs IH]; intros pre Empty; [reflexivity|]. destruct i; try discriminate.
  cbn [rev]. rewrite <- app_assoc,IH by assumption. reflexivity.
Qed.

Lemma block_start f l b locs rest : find_block l (fn_blocks f) = Some b ->
  b_insts b = locs ++ rest -> Fuse.prepared_insts locs = [] -> forall pm p q,
  window pm f (Exec l rest (b_jump b)) p q -> incoming_check pm f l p q = true.
Proof.
  intros Found Split Empty pm p q (blk & pre & B & Body & Check).
  rewrite Found in B. injection B as <-. rewrite Split in Body.
  apply app_inv_tail in Body. subst pre. rewrite <- (app_nil_r (rev locs)),skip_markers in Check by assumption. exact Check.
Qed.

Lemma helper_cut f D l i rest j : ready f D (Exec l (i::rest) j) -> inst_call i <> RCallNone ->
  vacant f (Exec l rest j).
Proof.
  intros R Call pm p q Win. destruct (before_window _ _ _ _ _ _ _ _ _ R Win) as [Start|[Keep _]].
  - exact (Call (seed_call _ _ _ Start)).
  - unfold passes in Keep. apply andb_true_iff in Keep as [_ Keep]. destruct (inst_call i); congruence.
Qed.
