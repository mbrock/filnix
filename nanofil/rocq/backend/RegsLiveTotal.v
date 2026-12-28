(** The allocator computes [[live|liveness]] while
    choosing registers and computes it again while
    checking them. Both passes finish within the
    iteration budget for any numbered graph of
    fewer than two to the fortieth blocks. The proof
    permits arbitrary successor lists and phi nodes. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Regs RegsProof LivenessRounds LivenessSweep LivenessCells RegsLiveSets.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition table := ZMap.t (list nat).
Definition lookup (s : table) i := nset_at i s.
Definition write (s : table) i xs := zmap_add_nat i xs s.
Definition empty := ZMap.empty (list nat).
Definition visit keep blocks := replace rb_idx lookup write nset_eqb (equation keep blocks).

Lemma read_empty i : nset_at i empty = [].
Proof. unfold empty, nset_at, zmap_find_nat. now rewrite ZF.empty_o. Qed.

Lemma empty_sorted : zmap_pts_wf empty.
Proof. intro i. rewrite read_empty. exact I. Qed.

Lemma read_written s i xs : lookup (write s i xs) i = xs.
Proof.
  unfold lookup, nset_at, write, zmap_find_nat, zmap_add_nat.
  now rewrite ZF.add_eq_o.
Qed.

Lemma read_unchanged s i j xs : j <> i -> lookup (write s i xs) j = lookup s j.
Proof.
  intro Other. unfold lookup, nset_at, write, zmap_find_nat, zmap_add_nat.
  now rewrite ZF.add_neq_o by lia.
Qed.

Lemma reverse_member {A : Type} (x : A) bs : In x (rev' bs) <-> In x bs.
Proof. unfold rev'. rewrite <- rev_alt. apply iff_sym, in_rev. Qed.

Theorem register_visits keep blocks bs :
  rblocks_indexed 0 bs ->
  visit_rules (rev' bs) rb_idx (live lookup Nat.eq_dec) (ready lookup (pts_wf 0))
    (visit keep blocks).
Proof.
  intro Indexed. apply (replacement_rules _ _ _ _ _ _ _ _ Nat.eq_dec).
  constructor.
  - exact read_written.
  - exact read_unchanged.
  - exact nset_eqb_spec.
  - intros xs ys X Y. apply (live_lists_differ Nat.lt).
    + intros x y. lia.
    + now apply points_sorted.
    + now apply points_sorted.
  - intros a s _ Good. apply equation_spec. exact Good.
  - intros a b s u t First Second Same Good Ready Before.
    rewrite reverse_member in First, Second.
    pose proof (indexed_unique _ _ _ _ Indexed First Second Same) as Eq. subst b.
    exact (equation_grows _ _ _ _ _ _ Good Ready Before).
Qed.

(** ## Counting rounds of the real solver

    The executable pass visits the blocks in reverse
    order. Its table of generated and killed temporaries
    stores the same equation that we used above. *)

Definition generators keep bs :=
  build_gk_map keep bs (ZMap.empty (list nat * list nat)).

Lemma scan_eq keep blocks bs xs s flag :
  rblocks_indexed 0 bs -> incl xs bs ->
  rlive_round_blocks keep blocks (generators keep bs) xs s flag =
  sweep (visit keep blocks) xs s flag.
Proof.
  intros Indexed Sub. revert s flag Sub.
  induction xs as [|rb rest IH]; intros s flag Sub; [reflexivity|].
  assert (Member : In rb bs) by (apply Sub; now left).
  assert (Tail : incl rest bs) by (intros a H; apply Sub; now right).
  cbn [rlive_round_blocks]. unfold generators at 1.
  rewrite (build_gk_map_in _ _ _ _ _ Indexed Member), sweep_cons.
  unfold visit, replace, equation, at_end, lookup.
  destruct (succs_live_out _ _ _ _ _ _ _) as [out across].
  destruct (rblock_gen_kill _ _) as [gen kill]. cbn [fst snd].
  destruct (nset_eqb _ _); apply IH; exact Tail.
Qed.

Definition round keep blocks bs := pass (rev' bs) (visit keep blocks).

Theorem rounds_eq fuel keep blocks bs s :
  rblocks_indexed 0 bs ->
  rlive_rounds fuel keep blocks (generators keep bs) (rev' bs) s =
  iterate (round keep blocks bs) fuel s.
Proof.
  intro Indexed. revert s. induction fuel as [|fuel IH]; intro s.
  - apply scan_eq; [exact Indexed|]. intros x Member. now rewrite reverse_member in Member.
  - cbn [rlive_rounds iterate]. rewrite IH. destruct (snd (iterate _ _ _)); auto.
Qed.

Definition within_rounds {A : Type} (bs : list A) := (Zlength bs < 2 ^ 40)%Z.

Lemma register_convergence keep blocks bs :
  rblocks_indexed 0 bs -> within_rounds bs ->
  snd (rlive_rounds 40 keep blocks (generators keep bs) (rev' bs) empty) = false.
Proof.
  intros Indexed Size. rewrite (rounds_eq _ _ _ _ _ Indexed).
  apply (sweep_finishes _ _ _ _ _ Nat.eq_dec (register_visits keep blocks bs Indexed)).
  - exact empty_sorted.
  - intros i t. unfold live, lookup. rewrite read_empty. reflexivity.
  - unfold within_rounds in Size. rewrite Zlength_correct. unfold rev'.
    rewrite <- rev_alt, length_rev, <- Zlength_correct. exact Size.
Qed.

Theorem rblock_liveness_total keep bs :
  rblocks_indexed 0 bs -> within_rounds bs ->
  exists lin out across, rblock_liveness keep bs = Some (lin,out,across).
Proof.
  intros Indexed Size.
  pose proof (register_convergence keep (build_rb_map bs (ZMap.empty rblock)) bs Indexed Size)
    as Stable.
  unfold rblock_liveness. fold (generators keep bs) empty.
  destruct (rlive_rounds _ _ _ _ _ _) as [lin change] eqn:Result.
  cbn [snd] in Stable. subst change.
  destruct (build_out_across_maps _ _ _ _ _ _) as [out across]. now exists lin,out,across.
Qed.
