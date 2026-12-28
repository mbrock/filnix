(** The AMD64 backend emits a full bounds check for
    several kinds of optimized checks. We show that
    each accepted pair of a check and its consumer
    remains acceptable after this change. All live
    permissions at the next instruction stay the same. *)

From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Syntax Cfg Validate Evidence.
From Backend Require Import Amd64FullCheck.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The first access

    A [[check_ahead|scheduled check]] can cover more
    bytes than its first consumer requires. Widening
    the upper bound preserves the permissions for
    that consumer, including its alignment. *)

Lemma extend_coverage i q lo own hi r al :
  own <= hi -> covered_access i q lo own r al = true ->
  covered_access i q lo hi r al = true.
Proof.
  unfold covered_access. destruct (raw_access i) as [[[[x kind] off] need]|]; [|discriminate].
  destruct (access_size_align kind) as [size align].
  rewrite !andb_true_iff, !Z.leb_le. intros Enough [[[[[Same Low] High] A1] A2] Match].
  repeat split; try assumption. lia.
Qed.

Lemma extend_consumer i q lo own hi r al :
  own <= hi -> proof_use i q lo own r al = true ->
  proof_use i q lo hi r al = true.
Proof.
  intros Enough. unfold proof_use.
  pose proof (extend_coverage i q lo own hi r al Enough) as Cover.
  destruct i; try easy.
  all: rewrite !andb_true_iff; intros [Good Heap]; split; [now apply Cover|exact Heap].
Qed.

Definition expands q p lo hi r al i :=
  Fuse.prepared_check i = Let q A (Check lo hi r al) [p].

Lemma expanded_range md classes i q p lo hi r al :
  valid_inst md classes i = true -> expands q p lo hi r al i ->
  exists own, own <= hi /\ access_fact i = Some (mkFact q p lo own r al).
Proof.
  intros Valid Full. unfold expands in Full.
  destruct (prepared_cases i) as [Same|(d & a & b & rights & align & args & Eq & Kind)].
  - rewrite Same in Full. subst i. exists hi. split; [lia|reflexivity].
  - rewrite Eq in Full. injection Full as -> -> -> -> -> ->.
    inversion Kind; subst; try solve [exists hi; split; [lia|reflexivity]].
    exists own. split; [|reflexivity].
    cbn [valid_inst valid_inst_by valid_op] in Valid.
    rewrite !andb_true_iff in Valid. apply Z.lt_le_incl, Z.ltb_lt. tauto.
Qed.


(** ## Moving the validator through a check

    A [[renew|renewal]] can depend on a proof from a
    different instruction. The backend checks the
    current pointer in full. Only the validated range
    and the newly defined name matter after that point. *)

Lemma prepared_after i live :
  evidence_after (Fuse.prepared_check i) live = evidence_after i live.
Proof.
  destruct (prepared_cases i) as [->|(q & lo & hi & r & al & args & -> & Kind)];
    [reflexivity|destruct Kind; reflexivity].
Qed.

Lemma expansion_fact i q p lo hi r al :
  expands q p lo hi r al i -> check_fact i = Some (mkFact q p lo hi r al).
Proof. intro Full. unfold expands in Full. now rewrite <- prepared_fact, Full. Qed.

Theorem expanded_step md classes s i rest live tail after q p lo hi r al :
  valid_inst md classes i = true -> expands q p lo hi r al i ->
  checked_inst_rest s i rest live = Some (tail,after) ->
  checked_inst_rest s (Let q A (Check lo hi r al) [p]) rest live = Some (tail,after).
Proof.
  intros Valid Full Step.
  destruct (expanded_range _ _ _ _ _ _ _ _ _ Valid Full) as (own & Enough & Access).
  pose proof (expansion_fact _ _ _ _ _ _ _ Full) as Fact.
  destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact Access Step)
    as (a & -> & Use & ->).
  cbn [f_q f_lo f_hi f_r f_al] in Use.
  cbn [checked_inst_rest negb]. rewrite (extend_consumer _ _ _ _ _ _ _ Enough Use).
  unfold after_check. rewrite <- (prepared_after i live).
  unfold expands in Full. now rewrite Full.
Qed.

Lemma prepared_definitions i :
  inst_temp_defs (Fuse.prepared_check i) = inst_temp_defs i.
Proof.
  destruct (prepared_cases i) as [->|(q & lo & hi & r & al & args & -> & Kind)];
    [reflexivity|destruct Kind; reflexivity].
Qed.

Lemma prepared_names ins :
  flat_map (fun i => map fst (inst_temp_defs i)) (Fuse.prepared_insts ins) =
    flat_map (fun i => map fst (inst_temp_defs i)) ins.
Proof.
  induction ins as [|i rest IH]; [reflexivity|].
  unfold Fuse.prepared_insts in *. destruct i; cbn [flat_map app];
    now rewrite ?prepared_definitions, IH.
Qed.

Theorem block_names ps bs :
  Fuse.defined_names ps (map Fuse.prepared_block bs) = Fuse.defined_names ps bs.
Proof.
  unfold Fuse.defined_names. f_equal.
  induction bs as [|b rest IH]; [reflexivity|].
  cbn [map flat_map Fuse.prepared_block b_phis b_insts]. now rewrite prepared_names, IH.
Qed.


(** ## The instructions between checks

    Preparation changes the check itself. It cannot
    change a raw memory instruction or turn any other
    instruction into an access through a proof name. *)

Lemma expanded_input i q p lo hi r al :
  expands q p lo hi r al i ->
  i = Let q A (Check lo hi r al) [p] \/ rechecked q lo hi r al i [p].
Proof.
  unfold expands. intros Full.
  destruct (prepared_cases i) as [Same|(d & a & b & rights & align & args & Eq & Kind)].
  - left. congruence.
  - rewrite Eq in Full. injection Full as -> -> -> -> -> ->. now right.
Qed.

Lemma expanded_raw i q p lo hi r al :
  expands q p lo hi r al i -> raw_access i = None.
Proof.
  intro Full. destruct (expanded_input _ _ _ _ _ _ _ Full) as [->|Kind];
    [reflexivity|destruct Kind; reflexivity].
Qed.

Lemma prepared_access i storage q place :
  Fuse.proven_access storage (Fuse.prepared_check i) q place =
  Fuse.proven_access storage i q place.
Proof.
  destruct (prepared_cases i) as [->|(d & lo & hi & r & al & args & -> & Kind)];
    [reflexivity|destruct Kind; reflexivity].
Qed.
