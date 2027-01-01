(** Bypassing a block introduces new phi edges. Their labels come from
    the predecessor map. Their values come from the successor phi or
    from a matching edge in the bypassed block. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalAddress.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma remove_key {X} (P : X -> Prop) m k : table P m -> table P (nm_remove k m).
Proof. intros M l x E. rewrite nm_find_remove in E. destruct (name_eqb _ _); [discriminate|exact (M _ _ E)]. Qed.
Lemma grouped ps : Forall (fun p : term * term => clean (snd p)) ps ->
  Forall (fun p => Forall clean (snd p)) (group_sorted_pairs ps).
Proof.
  intro H. induction H as [|[k v] ps V A IH]; [constructor|]. cbn [group_sorted_pairs].
  destruct (group_sorted_pairs ps) as [|[l vs] gs]; [assemble|]. destruct (term_eqb _ _); [unpack; assemble|assemble].
Qed.
Lemma edges bs : Forall body bs -> table (Forall clean) (edge_preds bs).
Proof.
  intro H. apply build,grouped,sorted,Forall_flat_map. eapply Forall_impl; [|exact H].
  intros b B. apply Forall_map,Forall_forall. intros; apply B.
Qed.
Lemma preds m l : table (Forall clean) m -> Forall clean (preds_of m l).
Proof. intro H. unfold preds_of. destruct (nm_find _ _) eqn:E; [exact (H _ _ E)|constructor]. Qed.
Lemma selected e ps : Forall clean ps -> success (fun r => clean (fst r) /\ Forall clean (snd r)) (select_phi_edge e ps).
Proof.
  intro H. induction H as [|a ps A H IH]; [exact I|]. cbn [select_phi_edge].
  destruct (pair_parts a) as [[p v]|] eqn:E; [destruct (term_eqb _ _); [split; [exact (proj2 (pair _ _ _ A E))|exact H]|]|];
    destruct (select_phi_edge _ _) as [[x ys]|]; try exact I; destruct IH as [X Y]; split; [exact X|now constructor|exact X|now constructor].
Qed.
Lemma forward m p v : table (Forall clean) m -> clean v -> clean (forwarded_val m p v).
Proof.
  intros M V. unfold forwarded_val. destruct (tmp_name v) as [|x [|]]; try exact V.
  destruct (nm_find _ _) eqn:E; [|exact V]. destruct (find _ _) as [a|] eqn:F; [|exact V].
  apply find_some in F as [I _]. destruct (pair_parts a) as [[lbl y]|] eqn:P; [|exact V].
  exact (proj2 (pair _ _ _ (proj1 (Forall_forall _ _) (M _ _ E) _ I) P)).
Qed.
Lemma retarget e t p m : clean t -> table body m -> table body (retarget_block e t p m).
Proof.
  intros T M. unfold retarget_block. destruct (nm_find _ _) eqn:E; [|exact M]. apply add; [exact M|].
  destruct (M _ _ E) as (L & P & U & J). split; [exact L|split; [exact P|split; [exact U|]]]. cbn [tb_jump].
  destruct (tb_jump _) as [| |f [|v [|x [|y [|]]]]|]; try exact J.
  - destruct (_ && _); [assemble|exact J].
  - destruct (String.eqb _ _); [|exact J]. unpack. destruct (term_eqb x e), (term_eqb y e); assemble.
Qed.
