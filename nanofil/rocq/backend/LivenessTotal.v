(** We prove that the [[frame]] allocator's liveness
    solver finishes for any graph in the compiler's
    block budget. It visits reachable blocks in
    postorder and then the remaining blocks. The
    proof counts the changes a single name can make
    over this traversal. *)

From Stdlib Require Import List Bool ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax Cfg.
From Backend Require Import Order Plan Fuse Liveness OrderNames OrderOperations
  LivenessRounds LivenessSweep LivenessCells LivenessNames RegsLiveTotal.
From Nanofil Require Dominance.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition write_names (m : nmap (list name)) i ns := nm_add i ns m.
Definition visit_name bs succs :=
  replace (fun i => i) names_at write_names names_eqb (LivenessNames.equation bs succs).

Definition decide_name (x y : name) : {x = y} + {x <> y}.
Proof.
  destruct (name_eqb x y) eqn:Test.
  - left. exact (term_eqb_eq _ _ Test).
  - right. intros ->. now rewrite term_eqb_refl in Test.
Defined.

Lemma name_visits bs succs order :
  visit_rules order (fun i => i) (live names_at decide_name)
    (ready names_at canonical) (visit_name bs succs).
Proof.
  apply (replacement_rules _ _ _ _ _ _ _ _ decide_name).
  constructor.
  - intros m i xs. unfold write_names, names_at. now rewrite nm_find_add, term_eqb_refl.
  - intros m i j xs Other. unfold write_names, names_at. rewrite nm_find_add.
    destruct (name_eqb j i) eqn:Same; [|reflexivity]. exfalso. now apply Other, term_eqb_eq.
  - exact names_equal.
  - intros xs ys X Y. apply (live_lists_differ before); [exact before_asym|exact X|exact Y].
  - intros a s _ Good. exact (proj1 (LivenessNames.equation_spec bs succs a _ Good)).
  - intros a b s u t _ _ -> Good Ready More. now apply LivenessNames.equation_grows.
Qed.

Lemma name_sweep bs succs order m :
  live_round order succs (inputs bs) (phi_edge_uses bs) m = pass order (visit_name bs succs) m.
Proof.
  unfold live_round, pass, sweep. generalize (m,false).
  induction order as [|l ls IH]; intros [s flag]; [reflexivity|].
  cbn [fold_left]. unfold update at 2. cbn [fst snd].
  unfold visit_name, replace, LivenessNames.equation, write_names, successors. cbn [fst snd].
  destruct (nm_find l (inputs bs)) as [[gen kill]|].
  - destruct (names_eqb (names_at s l) _); apply IH.
  - rewrite (proj2 (names_equal (names_at s l) _) eq_refl). apply IH.
Qed.

Lemma name_rounds fuel bs succs order m :
  live_rounds fuel (live_round order succs (inputs bs) (phi_edge_uses bs)) m =
  iterate (pass order (visit_name bs succs)) fuel m.
Proof.
  revert m. induction fuel as [|k IH]; intro m; [apply name_sweep|].
  cbn [live_rounds iterate]. rewrite IH. destruct (snd (iterate _ _ _)); auto.
Qed.

Theorem name_convergence bs succs order :
  within_rounds order ->
  snd (live_rounds 40 (live_round order succs (inputs bs) (phi_edge_uses bs)) nm_empty) = false.
Proof.
  intro Small. rewrite name_rounds. apply (sweep_finishes _ _ _ _ _ decide_name
    (name_visits bs succs order)).
  - intro l. unfold names_at. rewrite nm_find_empty. constructor.
  - intros i t. unfold live, names_at. rewrite nm_find_empty. reflexivity.
  - exact Small.
Qed.


(** ## The size of the traversal

    Reverse postorder contains no duplicates.
    The second part of the traversal excludes every
    label from the first part, even if the original
    list of blocks contains a repeated label. *)

Definition reached labels :=
  nm_of_list (map (fun l : name => (l,tt)) labels).

Definition traversal g bs :=
  rev' (cfg_rpo g) ++
  filter (fun l => negb (nm_mem l (reached (cfg_rpo g)))) (map fb_label bs).

Definition graph_blocks bs := map (fun b => mkBlock (fb_label b) [] [] (fb_jump b)) bs.

Lemma reached_member l labels : In l labels -> nm_mem l (reached labels) = true.
Proof.
  unfold reached, nm_of_list.
  enough (forall m, In l labels \/ nm_mem l m = true ->
    nm_mem l (fold_left (fun m p => nm_add (fst p) (snd p) m)
      (map (fun k : name => (k,tt)) labels) m) = true) as All by (intro H; apply All; now left).
  induction labels as [|a labels IH]; intros m Here.
  - destruct Here as [[]|Old]. exact Old.
  - cbn [map fold_left]. apply IH. rewrite nm_mem_add. cbn [fst snd].
    destruct Here as [[->|Member]|Old].
    + right. now rewrite term_eqb_refl.
    + now left.
    + right. now rewrite Old, orb_true_r.
Qed.

Lemma partition_length {A} (p : A -> bool) xs :
  length (filter p xs) + length (filter (fun a => negb (p a)) xs) = length xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|]. cbn [filter length].
  destruct (p x); cbn [negb length]; lia.
Qed.

Lemma traversal_length bs g :
  func_cfg (graph_blocks bs) = Some g ->
  length (traversal g bs) <= length bs.
Proof.
  intro Built. pose proof (proj1 (Dominance.func_cfg_ok _ _ Built)) as Good.
  set (test := fun l => nm_mem l (reached (cfg_rpo g))).
  assert (Part : incl (cfg_rpo g) (filter test (map fb_label bs))).
  { intros l Here. apply filter_In. split; [|now apply reached_member].
    destruct (Dominance.cfg_ok_closed _ _ Good l Here) as (ss & Found & _).
    rewrite (Dominance.cfg_ok_succs _ _ Good) in Found.
    destruct (Dominance.block_succs_some _ _ _ Found) as (b & Member & Label & _).
    apply in_map_iff in Member as (a & <- & Seen).
    apply in_map_iff. exists a. now split. }
  pose proof (NoDup_incl_length (Dominance.func_cfg_nodup _ _ Built) Part) as Count.
  pose proof (partition_length test (map fb_label bs)) as Size.
  unfold traversal, rev'. rewrite length_app, <- rev_alt, length_rev.
  rewrite length_map in Size. unfold test in *. lia.
Qed.


Theorem temp_liveness_total bs g :
  func_cfg (graph_blocks bs) = Some g -> within_rounds bs ->
  exists lin out, temp_liveness bs = Some (lin,out).
Proof.
  intros Built Small.
  assert (Enough : within_rounds (traversal g bs)).
  { unfold within_rounds in *. rewrite Zlength_correct in Small |- *.
    pose proof (traversal_length _ _ Built). lia. }
  pose proof (name_convergence bs (cfg_succs g) _ Enough) as Stable.
  unfold temp_liveness. fold (graph_blocks bs). rewrite Built.
  fold (reached (cfg_rpo g)) (traversal g bs) (inputs bs).
  destruct (live_rounds _ _ _) as [m change]. cbn [snd] in Stable. subst change.
  eexists. eexists. reflexivity.
Qed.
