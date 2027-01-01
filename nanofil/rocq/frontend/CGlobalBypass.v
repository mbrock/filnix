(** When the simplifier bypasses an empty block, it rewrites the
    successor phis and redirects jumps from all predecessors. Both
    the block index and the predecessor map must remain usable for
    the next bypass. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Text Order Pizlonate Liveness TermCfg Escape Promote Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptIr Simplify.
From Frontend Require Import CGlobalTerms CGlobalCallee CGlobalCode CGlobalEdges.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition bypassed st := table body (bs_index st) /\ table (Forall clean) (bs_preds st).
Lemma bypass entry e st : bypassed st -> bypassed (bypass_one entry e st).
Proof.
  intros [M P]. unfold bypass_one. destruct (nm_find e _) as [eb|] eqn:E; [|now split].
  destruct (M _ _ E) as (_ & EP & _ & J). destruct (tb_insts eb); [|now split].
  destruct (tb_jump eb) as [| |jf [|t [|]]|]; try now split. unpack. assert (T : clean t) by assumption.
  destruct (negb _); [now split|]. pose proof (preds _ e P) as A.
  destruct (preds_of _ e) as [|x xs]; [now split|]. destruct (_ || _); [now split|]. destruct (_ || _); [now split|].
  destruct (nm_find t _) as [tb|] eqn:G; [|now split]. destruct (M _ _ G) as (_ & TP & U & K).
  destruct (negb _); [now split|].
  match goal with |- context [fold_left ?step (tb_phis tb) ?init] =>
    assert (R : Forall clean (fst (fold_left step (tb_phis tb) init))); [|destruct (fold_left step (tb_phis tb) init) as [ps us]] end.
  { refine (folded clean (fun p => Forall clean (fst p)) _ _ _ _ TP _); [|constructor].
    intros [acc uses] tp C Q. cbn beta iota zeta. destruct tp as [| |pf [|d [|k [|[| | |pairs] [|]]]]|]; try now constructor.
    destruct (String.eqb pf "phi"); [|now constructor]. destruct (select_phi_edge _ _) as [[v rest]|] eqn:D; [|now constructor].
    constructor; [|exact C]. unpack. pose proof (selected e pairs ltac:(assumption)) as V. rewrite D in V.
    destruct V as [Y Z]. cbn [fst snd] in Y,Z |- *. assemble. apply Forall_app. split; [exact Z|].
    rewrite map_map. refine (across clean _ _ (x::xs) ltac:(now constructor) _). intros p B. cbn [fst]. assemble. apply forward; [|exact Y].
    apply build,Forall_flat_map. eapply Forall_impl; [|exact EP].
    intros [| |h [|dt [|ty [|[| | |vs] [|]]]]|] L; try constructor.
    destruct (String.eqb _ _), (tmp_name dt) as [|z [|]]; try constructor. unpack. assumption. constructor. }
  split; cbn [bs_index bs_preds].
  - apply remove_key. refine (folded _ (table body) _ _ _ _ A _).
    + intros; now apply retarget.
    + apply add; [exact M|]. split; [exact T|split; [|now split]]. cbn [tb_phis]. unfold rev'. rewrite <- rev_alt. now apply Forall_rev.
  - apply remove_key,add; [exact P|]. apply Forall_app. split; [apply filtered,preds; exact P|exact A].
Qed.
