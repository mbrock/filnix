(** Copy propagation builds its replacement table twice. The first
    table comes from copy instructions and the second from phi inputs
    after substitution. Both draw their operands from clean blocks. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptCopy.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalAddress CGlobalCode CGlobalReps CGlobalSubst.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma trivial classes reach bs out reps sm : Forall body bs ->
  trivial_phis_ctx classes reach bs = Some (out,reps,sm) -> Forall body out.
Proof.
  intros A E. unfold trivial_phis_ctx in E.
  match type of E with context [phi_worklist ?f ?p (nm_of_list ?ps) ?u []] =>
    assert (T : table (Forall clean) (nm_of_list ps));
    [|pose proof (work f p _ u [] T (Forall_nil _)) as H;
      destruct (phi_worklist f p _ u []) as [found|]; [|discriminate]] end.
  - apply build,Forall_flat_map. eapply Forall_impl; [|exact A]. intros b (_ & P & _). destruct (nm_mem _ _); [|constructor].
    apply Forall_flat_map. eapply Forall_impl; [|exact P].
    intros [| |f [|d [|k [|[| | |args] [|]]]]|] C; try constructor.
    destruct (String.eqb f "phi"), (tmp_name d) as [|x [|]]; try constructor.
    destruct (map_option _ args) eqn:M; constructor; [|constructor]. unpack.
    refine (mapped clean clean _ args _ _ ltac:(assumption) M).
    intros a v U V. destruct (pair_parts a) as [[lbl y]|] eqn:Y; [|discriminate].
    exact (copied _ _ _ _ (proj2 (pair _ _ _ U Y)) V).
  - destruct (chain_reps _) eqn:C; [|discriminate]. destruct (reps_blocks_map _ _) as [[ys mv]|] eqn:R; [|discriminate].
    injection E as <- _ _. exact (replace _ (chains _ _ (sorted _ _ _ H) C) _ _ _ A R).
Qed.

Lemma encode bs : Forall body bs -> Forall clean (map block_term bs).
Proof. intro A. refine (across _ _ _ _ A _). intros b (L & P & U & J). unfold block_term. assemble. Qed.

Theorem copy fn rs : clean fn -> success result (copy_context fn rs).
Proof.
  intro H. destruct fn as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try exact I.
  cbn [copy_context]. destruct (negb _); [exact I|]. destruct (map_option _ _) eqn:E; [|exact I].
  destruct (calls_setjmp _); [exact H|]. destruct (term_cfg _); [|exact I]. destruct (cfg_idoms _); [|exact I].
  destruct (negb _); [exact H|]. unpack. pose proof (blocks xs _ ltac:(assumption) E) as B.
  destruct (chain_reps _) as [m|] eqn:C; [|exact I]. assert (M : table clean m).
  { eapply chains; [|exact C]. apply Forall_flat_map. eapply Forall_impl; [|exact B].
    intros b (_ & _ & U & _). destruct (nm_mem _ _); [|constructor]. apply Forall_flat_map. eapply Forall_impl; [|exact U].
    intros [| |h [|d [|k [|o [|[| | |[|src [|]]] [|]]]]]|] K; try constructor.
    destruct (_ && _), (tmp_name d) as [|x [|]]; try constructor.
    destruct (copy_value _ _ _) eqn:V; constructor; [|constructor]. unpack. exact (copied _ _ src _ ltac:(assumption) V). }
  destruct (reps_blocks_map _ _) as [[ys sm]|] eqn:Y; [|exact I].
  destruct (trivial_phis_ctx _ _ _) as [[[out phis] mv]|] eqn:Q; [|exact I].
  unfold result. cbn [success fst]. assemble. exact (encode _ (trivial _ _ _ _ _ _ (replace _ M _ _ _ B Y) Q)).
Qed.
