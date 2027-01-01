(** The dominator walk carries the current slot values to child
    blocks. On each outgoing edge it records the predecessor label
    and value that a new phi will read. The label comes from a lookup
    in the original block table, even for unreachable blocks. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Opt Require Import Provenance OptPromote.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalSlots.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma labels {X} (ps : list (name * X)) : Forall (fun p => clean (fst p)) ps ->
  forall l v, nm_find l (nm_of_list ps) = Some v -> clean l.
Proof.
  intro A. unfold nm_of_list. refine (folded _ (fun m => forall l v, nm_find l m = Some v -> clean l) _ _ _ _ A _).
  - intros m p IH P l v E. rewrite nm_find_add in E. destruct (name_eqb _ _) eqn:N; [|eapply IH; eassumption].
    apply term_eqb_eq in N. now subst l.
  - intros l v E. rewrite nm_find_empty in E. discriminate.
Qed.
Definition fresh_table := table (Forall (fun p : term * term => clean (snd p))).
Lemma at_label phi l : fresh_table phi -> Forall (fun p => clean (snd p)) (phis_at phi l).
Proof. intro T. unfold phis_at. destruct (nm_find _ _) eqn:E; [exact (T _ _ E)|constructor]. Qed.
Lemma fresh fuel counts n : clean (fst (fresh_phi fuel counts n)).
Proof. revert n. induction fuel; intro n; cbn [fresh_phi]; [constructor|]. destruct (nm_mem _ _); [apply IHfuel|constructor]. Qed.

Lemma insts slots alloc l old new cur xs acc mv : table clean cur -> Forall clean xs -> Forall clean acc ->
  success (fun p => state (fst p)) (insts_renamed_ctx slots alloc l old new cur xs acc mv).
Proof.
  intros C A. revert old new cur C acc mv. induction A as [|i xs H A IH]; intros old new cur C acc mv U.
  - cbn [insts_renamed_ctx success fst]. split; [exact C|]. cbn [snd]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - cbn [insts_renamed_ctx]. pose proof (rename slots alloc cur i C H) as R.
    destruct (inst_renamed _ _ _ _) as [[next ins]|]; [|exact I]. destruct R as [T O].
    destruct (emission_sites_rev _ _ _ _ _). apply IH; [exact T|]. rewrite rev_append_rev,Forall_app.
    split; [now apply Forall_rev|exact U].
Qed.

Definition good (r : renamed_ctx) := body (fst (fst r)) /\ Forall (fun p => clean (snd p)) (snd (fst r)).
Definition valid (block : name -> nmap term -> option (nmap term * renamed_ctx)) :=
  forall l cur, table clean cur -> success (fun r => table clean (fst r) /\ good (snd r)) (block l cur).

Lemma block_ok slots alloc phi bs succs : Forall body bs -> fresh_table phi ->
  valid (block_renamed_ctx slots alloc phi (nm_of_list (map (fun b => (tb_label b,b)) bs)) succs).
Proof.
  intros B T l cur C. unfold block_renamed_ctx. destruct (nm_find l _) as [b|] eqn:F; [|exact I].
  assert (L : clean l) by (eapply labels; [|exact F]; apply Forall_map; eapply Forall_impl; [|exact B]; intros x X; exact (proj1 X)).
  pose proof (build body (map (fun b => (tb_label b,b)) bs) ltac:(now apply Forall_map) _ _ F) as (_ & P & U & J).
  match goal with |- context [insts_renamed_ctx _ _ _ _ _ ?c _ _ _] =>
    assert (M : table clean c); [|pose proof (insts slots alloc l 0 0 c _ [] [] M U (Forall_nil _)) as R;
      destruct (insts_renamed_ctx _ _ _ _ _ _ _ _ _) as [[[next ins] sm]|]; [|exact I]] end.
  - refine (folded _ _ _ _ _ _ (at_label _ l T) C). intros m p A X. apply add; [exact A|]. unfold tmp. assemble.
  - destruct (nm_find l succs); [|exact I]. destruct R as [N V]. cbn [fst snd] in N,V.
    split; [exact N|]. split; [exact (conj L (conj P (conj V J)))|].
    apply Forall_flat_map,Forall_forall. intros s _. apply Forall_flat_map,Forall_forall. intros p _.
    destruct (nm_find _ next) eqn:E; [|constructor]. pose proof (N _ _ E). constructor; [cbn [snd]; assemble|constructor].
Qed.

Lemma subtree fuel block kids l cur done : valid block -> table clean cur -> Forall good done ->
  success (Forall good) (subtree_renamed_ctx fuel block kids l cur done).
Proof.
  intro B. revert l cur done. induction fuel as [|fuel IH]; intros l cur done C D; [exact I|].
  cbn [subtree_renamed_ctx]. pose proof (B l cur C) as R. destruct (block l cur) as [[next r]|]; [|exact I].
  destruct (nm_find l kids); [|exact I]. destruct R as [T G].
  eapply folded with (P:=fun _ => True); [|apply Forall_forall; auto|now constructor].
  intros [d|] k A _; [now apply IH|exact I].
Qed.
