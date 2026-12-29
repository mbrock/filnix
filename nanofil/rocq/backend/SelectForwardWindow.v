(** A load can reuse an earlier bounds [[check]] if the machine still
    holds the address and [[lower]] that passed it. We follow both
    values until an instruction replaces one or calls a helper. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Walk Dominance Cfg.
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

(** A local [[check]] introduces a separate address without changing the
    heap. We still check that its destination spares the saved homes. *)
Definition passes pm p q i :=
  (match i with Let _ A (CheckLocal _ _ _ _ _) _ => true | _ => evidence_preserving i end) &&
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

Definition away pm p q h := negb (same_home h (pm_home pm p) ||
  same_home h (pm_lower pm p) || same_home h (pm_home pm q)).

(** A [[phi]] can overwrite a dead pointer even if it defines a different
    name. We check both cells of each pointer destination against the
    address, its lower and the checked temporary. *)
Definition carries pm p q ph := match ph with Phi d k _ =>
  negb (name_eqb d p || name_eqb d q) && away pm p q (pm_home pm d) &&
    match k with P => away pm p q (pm_lower pm d) | _ => true end end.

(** We order the blocks without [[poll]] edges because the collector can
    reclaim the object at a poll. We still test every edge into a join,
    including those we omitted from the ordering. *)
Definition edges (bs : list block) :=
  flat_map (fun b => map (fun t => (b,t)) (jump_targets (b_jump b))) bs.

Definition order bs :=
  let next := nm_of_list (map (fun b => (b_label b,
    map edge_label (filter (fun t => negb (is_poll t)) (jump_targets (b_jump b))))) bs) in
  match reverse_postorder (S (length bs + length (edges bs))) (map b_label bs) next nm_empty [] with
  | Some (_,ls) => ls | None => [] end.

Definition arrivals (m : nmap (list (block * target))) l :=
  match nm_find l m with Some xs => xs | None => [] end.

Definition predecessors es := fold_right (fun e m => let l := edge_label (snd e) in
  nm_add l (e :: arrivals m l) m) nm_empty es.

(** A chain of diamonds can have exponentially many paths. Each arm
    reads the same table entry for their common predecessor. A missing
    entry forces the predecessor to establish the check itself. *)
Definition accepts pm p q first blocks preds (known : nmap unit) l :=
  match nm_find l blocks, arrivals preds l with
  | Some b, e::es => negb (name_eqb first l) && forallb (carries pm p q) (b_phis b) &&
      forallb (fun xt => let x := fst xt in negb (is_poll (snd xt)) &&
        checked_since pm p q (nm_mem (b_label x) known) (rev (b_insts x))) (e::es)
  | _,_ => false end.

Definition incoming ls pm f l p q := match fn_blocks f with
  | [] => false
  | first::bs =>
    let test := accepts pm p q (b_label first) (index_first (map (fun b => (b_label b,b)) (first::bs)))
      (predecessors (edges (first::bs))) in
    nm_mem l (fold_left (fun m k => if test m k then nm_add k tt m else m) ls nm_empty)
  end.

Definition incoming_check pm f l p q := incoming (order (fn_blocks f)) pm f l p q.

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

Definition forward_roots md (K : oid -> Prop) ro l u :=
  let pm := lo_place (layout_of md) (lf_fn (lc_frame l)) in
  forall p q ptr, forward_window md (lc_frame l) p q ptr ->
    forall d, pm_lower pm p = HSlot d ->
    let b := read_at S64 (bytes u) (get_reg S64 RBP u - d) in
    (exists i, ptr_cap ptr = Amd64Checks.object_cap i (ro i) /\ K i) /\ native_root (lc_mem l) ro b (ptr_cap ptr) /\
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

Lemma listed es x t : In (x,t) es -> In (x,t) (arrivals (predecessors es) (edge_label t)).
Proof.
  unfold predecessors. induction es as [|[y u] es IH]; [contradiction|].
  cbn [fold_right snd]. unfold arrivals at 1. rewrite nm_find_add.
  intros [Eq|Member].
  - injection Eq as -> ->. rewrite name_eqb_refl. now left.
  - specialize (IH Member). destruct (name_eqb _ _) eqn:E; [|exact IH].
    right. now rewrite <- (proj1 (name_eqb_true _ _) E).
Qed.

(** Adding a label cannot invalidate an earlier entry. The proof works
    for any order, so a bad order can only miss a chance for reuse. *)
Lemma table_sound pm p q first blocks preds ls :
  let test := accepts pm p q first blocks preds in
  let m := fold_left (fun m k => if test m k then nm_add k tt m else m) ls nm_empty in
  forall l, nm_mem l m = true -> test m l = true.
Proof.
  intros test. induction ls using rev_ind.
  - cbn [fold_left]. intros l. unfold nm_mem. rewrite nm_find_empty. discriminate.
  - rewrite fold_left_app. cbn [fold_left]. generalize IHls.
    generalize (fold_left (fun m k => if test m k then nm_add k tt m else m) ls nm_empty).
    intros m IH l. destruct (test m x) eqn:X; [|apply IH]. rewrite nm_mem_add,orb_true_iff.
    intro Hit. assert (Old : test m l = true).
    { destruct Hit as [Eq|InM]; [now rewrite (proj1 (name_eqb_true _ _) Eq)|now apply IH]. }
    unfold test, accepts in Old |- *. destruct (nm_find _ _) as [b|]; [|discriminate].
    destruct (arrivals _ _) as [|e es]; [discriminate|]. rewrite !andb_true_iff,!forallb_forall in Old |- *.
    destruct Old as [Keep All]. split; [exact Keep|]. intros xt Member. specialize (All xt Member).
    rewrite andb_true_iff in All |- *. destruct All as [Poll Pass]. split; [exact Poll|].
    rewrite nm_mem_add. revert Pass. generalize (rev (b_insts (fst xt))). intros xs.
    induction xs as [|i xs IHxs]; cbn [checked_since].
    + intros ->. apply orb_true_r.
    + rewrite !orb_true_iff,!andb_true_iff. tauto.
Qed.

Lemma incoming_facts pm f l p q : incoming_check pm f l p q = true ->
  (forall first bs, fn_blocks f = first::bs -> b_label first <> l) /\
  (forall b, find_block l (fn_blocks f) = Some b -> forallb (carries pm p q) (b_phis b) = true) /\
  (forall prev t, In prev (fn_blocks f) -> In t (jump_targets (b_jump prev)) -> edge_label t = l ->
    is_poll t = false /\
    checked_since pm p q (incoming_check pm f (b_label prev) p q) (rev (b_insts prev)) = true).
Proof.
  unfold incoming_check, incoming.
  destruct (fn_blocks f) as [|a bs]; [discriminate|].
  intro Test. apply table_sound in Test. unfold accepts in Test. rewrite index_first_eq in Test.
  assert (Lookup : forall xs, lookup l (map (fun b => (b_label b,b)) xs) = find_block l xs).
  { induction xs as [|x xs IH]; [reflexivity|]. cbn [map lookup find_block]. now rewrite IH,name_eqb_sym. }
  rewrite Lookup in Test. revert Test. destruct (find_block _ _) as [b|]; [|discriminate].
  destruct (arrivals _ _) as [|e es] eqn:Only; [discriminate|].
  rewrite !andb_true_iff,!negb_true_iff.
  intros [[First Phis] All]. split; [intros x xs Eq; injection Eq as <- <-; now apply name_eqb_false|].
  split; [intros x Eq; now injection Eq as <- |]. intros x t Member Edge Label.
  assert (Hit : In (x,t) (edges (a::bs))).
  { apply in_flat_map. exists x. split; [exact Member|]. now apply in_map with (f:=fun u => (x,u)). }
  apply listed in Hit. rewrite Label,Only in Hit. apply forallb_forall with (x:=(x,t)) in All; [|exact Hit].
  apply andb_true_iff in All as [Poll Check]. split; [now apply negb_true_iff|exact Check].
Qed.

Lemma no_poll pm f l p q from : incoming_check pm f l p q = true -> polls_into f from l = false.
Proof.
  intros Test. destruct (polls_into f from l) eqn:Polled; [|reflexivity]. pose proof Polled as Look.
  unfold polls_into in Look. destruct (find_block _ _) as [b|] eqn:Found; [|discriminate].
  destruct (find_block_in _ _ _ Found) as [Member <-]. apply existsb_exists in Look as ([dst|dst] & Edge & Eq); [discriminate|].
  destruct (proj2 (proj2 (incoming_facts _ _ _ _ _ Test)) b (Poll dst) Member Edge (proj1 (name_eqb_true _ _) Eq)). discriminate.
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
