(** A load can reuse an earlier bounds [[check]] if the register still
    holds the address that passed it. We reject the load if an
    instruction overwrites the register or calls a helper between
    the check and the load. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate Walk Dominance.
From Nanofil Require Evidence.
From Backend Require Import Plan Regs Located LocatedAllocation LocatedLive LocatedNeed SelectDriver
  SelectHomes Amd64NativeHeap.
Import ListNotations.
Local Open Scope Z_scope.

Definition avoids pm h d := negb (same_home h (pm_home pm d) || same_home h (pm_lower pm d)).

Definition passes pm p q i := evidence_preserving i &&
  match inst_call i with
  | RCallNone => forallb (fun dk => let d := fst dk in
      avoids pm (pm_home pm p) d && avoids pm (pm_lower pm p) d && avoids pm (pm_home pm q) d)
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

(** The target block must have exactly one predecessor block. Its
    check must survive every instruction up to the jump. A [[poll]]
    can collect the object and a [[phi]] can overwrite the address,
    so we stop at either one. *)
Definition incoming_check pm f l p q :=
  match fn_blocks f, find_block l (fn_blocks f), filter (points_to l) (fn_blocks f) with
  | first::_, Some b, [prev] =>
    match b_phis b with
    | [] => negb (name_eqb (b_label first) l) && negb (polls_into f (b_label prev) l) &&
      checked_since pm p q false (rev (b_insts prev))
    | _ => false end
  | _,_,_ => false
  end.

Definition window pm f pt p q := match pt with
  | Snapshot _ _ => False
  | Enter l _ => incoming_check pm f l p q = true
  | Exec l tail _ => exists b pre, find_block l (fn_blocks f) = Some b /\
    b_insts b = pre ++ tail /\ checked_since pm p q (incoming_check pm f l p q) (rev pre) = true
  end.

Definition forward_window md fr p q ptr :=
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  window pm f (lf_at fr) p q /\ In (p,P) (function_temps f) /\ In (q,A) (function_temps f) /\
  (exists r, pm_home pm p = HReg r) /\ (exists d, pm_lower pm p = HSlot d) /\
  pm_home pm q = HGhost q false /\ read_temp pm (lf_store fr) q A = Some (WPtr ptr).

Definition forward_roots md (K : Z -> Prop) ro l :=
  forall p q ptr, forward_window md (lc_frame l) p q ptr ->
    exists b, K b /\ native_root (lc_mem l) ro b (ptr_cap ptr).

(** We keep the address through the jump so that a successor can
    reuse the check even when the pointer itself is dead. *)
Definition forward_homes md l :=
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  forall p q ptr, forward_window md fr p q ptr ->
    lf_store fr (pm_home pm p) = CWord (WInt (ptr_addr ptr)).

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

Lemma incoming_facts pm f l p q : incoming_check pm f l p q = true ->
  (forall first bs, fn_blocks f = first::bs -> b_label first <> l) /\
  (forall b, find_block l (fn_blocks f) = Some b -> b_phis b = []) /\
  (forall prev t, In prev (fn_blocks f) -> In t (jump_targets (b_jump prev)) -> edge_label t = l ->
    polls_into f (b_label prev) l = false /\ checked_since pm p q false (rev (b_insts prev)) = true).
Proof.
  unfold incoming_check. destruct (fn_blocks f) as [|a bs]; [discriminate|].
  destruct (find_block _ _) as [b|]; [|discriminate].
  destruct (filter _ _) as [|prev [|other more]] eqn:Only; try discriminate.
  destruct (b_phis b) eqn:Phis; [|discriminate]. rewrite !andb_true_iff,!negb_true_iff.
  intros [[First Poll] Check]. split; [intros x xs Eq; injection Eq as <- <-; now apply name_eqb_false|].
  split; [intros x Eq; now injection Eq as <- |]. intros x t Member Edge Label.
  assert (Hit : In x (filter (points_to l) (a::bs))).
  { apply filter_In. split; [exact Member|]. apply existsb_exists. exists t. split; [exact Edge|now apply name_eqb_true]. }
  rewrite Only in Hit. destruct Hit as [<-|[]]. auto.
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
