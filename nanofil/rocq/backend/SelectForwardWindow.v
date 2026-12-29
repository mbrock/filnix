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
  | HalfCheck Lower _ _ _ _ | HalfCheck Upper _ _ Write _ => true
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

Fixpoint checked_since pm p q revpre := match revpre with
  | [] => false
  | i::rest => starts_check p q i || (passes pm p q i && checked_since pm p q rest)
  end.

Definition reads_checked q i := match raw_access i with
  | Some (d,XLoad _,_,_) | Some (d,XWidth _,_,_) => name_eqb q d
  | _ => false end.

Fixpoint reads_later pm p q xs := match xs with
  | [] => false
  | i::rest => reads_checked q i || (passes pm p q i && reads_later pm p q rest)
  end.

(** A block entry has no preceding instructions. A call or a poll
    breaks the interval even if control stays in the same function. *)
Definition window pm f pt p q :=
  exists l tail j b pre, pt = Exec l tail j /\ find_block l (fn_blocks f) = Some b /\
    b_insts b = pre ++ tail /\ checked_since pm p q (rev pre) = true /\ reads_later pm p q tail = true.

Definition forward_window md fr p q ptr :=
  let f := lf_fn fr in let pm := lo_place (layout_of md) f in
  window pm f (lf_at fr) p q /\ In (p,P) (function_temps f) /\ In (q,A) (function_temps f) /\
  (exists r, pm_home pm p = HReg r) /\ (exists d, pm_lower pm p = HSlot d) /\
  pm_home pm q = HGhost q false /\ read_temp pm (lf_store fr) q A = Some (WPtr ptr).

Definition forward_roots md (K : Z -> Prop) ro l :=
  forall p q ptr, forward_window md (lc_frame l) p q ptr ->
    exists b, K b /\ native_root (lc_mem l) ro b (ptr_cap ptr).

(** For now we check the address register between the check and its
    use in one block. An allocation proof that follows the address
    across blocks can replace this condition without changing which
    objects we keep. *)
Definition forward_homes md l :=
  let fr := lc_frame l in let pm := lo_place (layout_of md) (lf_fn fr) in
  forall p q ptr, forward_window md fr p q ptr ->
    lf_store fr (pm_home pm p) = CWord (WInt (ptr_addr ptr)).

Lemma before_window pm f l tail j p q i D : ready f D (Exec l (i::tail) j) ->
  window pm f (Exec l tail j) p q ->
  starts_check p q i = true \/ (passes pm p q i = true /\ window pm f (Exec l (i::tail) j) p q).
Proof.
  intros R (l' & xs & j' & b & pre & Eq & B & Body & Checked & Later). injection Eq as <- <- <-.
  inversion R as [| |blk k ins Found Reach Suffix Bound Scope]; subst.
  rewrite B in Found. injection Found as <-.
  assert (Split : b_insts b = firstn k (b_insts b) ++ i::tail) by now rewrite <- Suffix,firstn_skipn.
  assert (Prefix : pre = firstn k (b_insts b) ++ [i]).
  { apply app_inv_tail with (l:=tail). rewrite <- app_assoc. exact (eq_trans (eq_sym Body) Split). }
  rewrite Prefix,rev_app_distr in Checked. cbn [rev app checked_since] in Checked.
  apply orb_true_iff in Checked as [H|H]; [now left|]. apply andb_true_iff in H as [Keep Prev].
  right. split; [exact Keep|]. exists (b_label b),(i::tail),(b_jump b),b,(firstn k (b_insts b)).
  split; [reflexivity|]. split; [exact B|]. split; [exact Split|]. split; [exact Prev|].
  cbn [reads_later]. now rewrite Keep,Later,orb_true_r.
Qed.

Lemma empty_window pm f l b p q : find_block l (fn_blocks f) = Some b ->
  ~ window pm f (Exec l (b_insts b) (b_jump b)) p q.
Proof.
  intros B (l' & xs & j & b' & pre & Eq & Found & Body & Checked & _). injection Eq as <- <- <-.
  rewrite B in Found. injection Found as <-. apply (f_equal (@length _)) in Body.
  rewrite length_app in Body. destruct pre; [discriminate|cbn in Body; lia].
Qed.

Definition vacant f pt := forall pm p q, ~ window pm f pt p q.

Lemma arrival f l pred : vacant f (Enter l pred).
Proof. intros pm p q (? & ? & ? & ? & ? & Bad & _). discriminate. Qed.

Lemma skip_markers pm p q xs pre : Fuse.prepared_insts xs = [] ->
  checked_since pm p q (rev xs ++ pre) = checked_since pm p q pre.
Proof.
  revert pre. induction xs as [|i xs IH]; intros pre Empty; [reflexivity|]. destruct i; try discriminate.
  cbn [rev]. rewrite <- app_assoc,IH by assumption. reflexivity.
Qed.

Lemma block_start f l b locs rest : find_block l (fn_blocks f) = Some b ->
  b_insts b = locs ++ rest -> Fuse.prepared_insts locs = [] -> vacant f (Exec l rest (b_jump b)).
Proof.
  intros Found Split Empty pm p q (lbl & tail & j & blk & pre & Eq & B & Body & Check & _).
  injection Eq as <- <- <-. rewrite Found in B. injection B as <-. rewrite Split in Body.
  apply app_inv_tail in Body. subst pre. rewrite <- (app_nil_r (rev locs)),skip_markers in Check by assumption. discriminate.
Qed.

Lemma helper_cut f D l i rest j : ready f D (Exec l (i::rest) j) -> inst_call i <> RCallNone ->
  vacant f (Exec l rest j).
Proof.
  intros R Call pm p q Win. destruct (before_window _ _ _ _ _ _ _ _ _ R Win) as [Start|[Keep _]].
  - exact (Call (seed_call _ _ _ Start)).
  - unfold passes in Keep. apply andb_true_iff in Keep as [_ Keep]. destruct (inst_call i); congruence.
Qed.
