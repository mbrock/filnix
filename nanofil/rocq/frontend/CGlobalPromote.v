(** Promotion inserts new phis at the blocks chosen by the frontier
    analysis. Their destinations are fresh and their arguments come
    from the slot values recorded during the dominator walk. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote GetterSource GetterCopies.
From Backend Require OrderNames.
From Opt Require Import Provenance OptPromote.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalCode CGlobalCopy CGlobalSlots CGlobalWalk.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma args rs : Forall good rs -> table (Forall clean)
  (fold_left (fun m r => fold_left (fun m a => nm_add (fst a) (snd a :: names_at m (fst a)) m)
    (snd (fst r)) m) rs nm_empty).
Proof.
  intro A. refine (folded _ _ _ _ _ _ A (empty _)). intros m r M [_ R].
  refine (folded _ _ _ _ _ _ R M). intros q p Q V. apply add; [exact Q|]. constructor; [exact V|].
  unfold names_at. destruct (nm_find _ _) eqn:E; [exact (Q _ _ E)|constructor].
Qed.
Lemma class w k : slot_class w = Some k -> clean k.
Proof. destruct w; try discriminate. cbn [slot_class]. destruct (_ || _); [|destruct (_ || _)]; try discriminate; intros [= <-]; constructor. Qed.

Lemma roots rs addrs counts fuel bs g idom : Forall body bs ->
  success (fun p => Forall body (fst (fst (fst (fst p))))) (promote_roots_ctx rs addrs counts fuel bs g idom).
Proof.
  intro A. unfold promote_roots_ctx.
  match goal with |- context [live_rounds ?k ?step ?m] => generalize (live_rounds k step m) end.
  intro live. destruct (snd live); [exact I|]. destruct (cfg_frontiers _ _); [|exact I]. destruct (map_option _ _); [|exact I].
  match goal with |- context [fold_left ?step ?xs ([],nm_empty,0%Z)] =>
    assert (T : fresh_table (snd (fst (fold_left step xs ([],nm_empty,0%Z)))));
    [|destruct (fold_left step xs ([],nm_empty,0%Z)) as [[placed phi] num]] end.
  { eapply folded with (P:=fun _ => True) (Q:=fun st => fresh_table (snd (fst st))); [|apply Forall_forall; auto|apply empty].
    intros [[pl pa] idx] lv M _. cbn beta iota zeta. pose proof (fresh fuel counts idx) as F. destruct (fresh_phi _ _ _).
    apply add; [exact M|]. constructor; [exact F|now apply at_label]. }
  cbn [fst snd] in T. destruct (dom_children _ _); [|exact I].
  match goal with |- context [subtree_renamed_ctx ?f ?b ?k ?l ?z []] =>
    set (block := b) in *; set (zero := z) in *;
    assert (B : valid block) by (apply block_ok; assumption);
    assert (Z : table clean zero) by (apply zeros, empty);
    pose proof (subtree f block k l zero [] B Z (Forall_nil _)) as R;
    destruct (subtree_renamed_ctx f block k l zero []) as [reached_bs|]; [|exact I] end.
  match goal with |- success _ (match ?run with _ => _ end) =>
    assert (All : success (Forall good) run); [|destruct run as [all|]; [|exact I]] end.
  - refine (folded _ _ _ _ _ _ A R). intros [done|] b H _; [|exact I]. cbn beta iota zeta.
    destruct (nm_mem _ _); [exact H|]. pose proof (B (tb_label b) zero Z) as U.
    destruct (block _ _) as [[cur r]|]; [|exact I]. constructor; [exact (proj2 U)|exact H].
  - assert (G : Forall good (rev' all)) by (unfold rev'; rewrite <- rev_alt; now apply Forall_rev).
    destruct (map_option _ bs) eqn:D; [|exact I]. refine (mapped _ body _ _ _ _ A D). intros b y C Y.
    match type of Y with context [nm_find ?l (nm_of_list ?ps)] =>
      assert (M : table body (nm_of_list ps)) by (apply build,Forall_map; eapply Forall_impl; [|exact G]; intros x X; exact (proj1 X));
      destruct (nm_find l (nm_of_list ps)) eqn:F; [|discriminate] end.
    injection Y as <-. destruct (M _ _ F) as (_ & P & U & J). split; [exact (proj1 C)|]. split; [|exact (conj U J)].
    cbn [tb_phis]. apply Forall_app. split; [exact P|]. apply Forall_flat_map. eapply Forall_impl; [|apply at_label; exact T].
    intros vt V. destruct (nm_find (fst vt) _) as [w|]; [|constructor]. destruct (slot_class w) eqn:W; [|constructor].
    destruct (nm_find (TApp "-" _) _) eqn:N; [|constructor]. pose proof (class _ _ W). unfold tmp. assemble.
    apply Forall_forall. intros v Here. apply (proj1 (OrderNames.names_present _ _)) in Here.
    exact (proj1 (Forall_forall _ _) (args _ G _ _ N) v Here).
Qed.

Theorem promote filc fn rs : clean fn -> success result (promote_context filc fn rs).
Proof.
  intro H. destruct fn as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try exact I.
  cbn [promote_context]. destruct (negb _); [exact I|]. destruct (map_option _ _) eqn:E; [|exact I].
  destruct (calls_setjmp _); [exact H|]. destruct (negb _); [exact H|]. unpack.
  pose proof (blocks xs _ ltac:(assumption) E) as A. destruct (promotable _ _ _) as [an|]; [|exact I].
  match goal with |- success _ (match ?run with _ => _ end) => destruct run as [[[[bs' rs'] an']|]|] eqn:S; [| |exact I] end.
  1: assert (G : Forall body bs').
    { destruct (split_roots _ _ _) as [|s ss]; [discriminate|]. destruct (strict_ssa_cfg _ _ _); [|discriminate].
      match type of S with context [split_words_ctx ?p ?ss ?a ?c ?z ?bs ?rs] =>
        pose proof (split_all p ss a c z bs rs A) as B; destruct (split_words_ctx p ss a c z bs rs) as [[ys records] changed] end.
      destruct (promotable _ _ _); [|discriminate]. destruct (_ && _); [|discriminate]. injection S as <- _ _. exact B. }
  1: clear A; rename G into A.
  all: clear S; cbn beta iota zeta; destruct (an_roots _) as [|q qs].
  all: try solve [pose proof (encode _ A); unfold result; cbn [success fst]; assemble].
  all: destruct (strict_ssa_cfg _ _ _) as [[g idom]|]; [|pose proof (encode _ A); unfold result; cbn [success fst]; assemble].
  all: match goal with |- context [promote_roots_ctx ?s ?a ?c ?z ?bs ?g ?idom] =>
      pose proof (roots s a c z bs g idom A) as R; destruct (promote_roots_ctx s a c z bs g idom) as [[[[[ys mv] pl] ad] w]|]; [|exact I] end.
  all: pose proof (encode ys R); unfold result; cbn [success fst]; assemble.
Qed.
