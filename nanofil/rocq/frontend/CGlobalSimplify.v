(** Simplification preserves atomic global names in every function
    that it returns. This discharges the same obligation for callee
    preparation and for a separate simplification pass, including
    passes selected by an explicit list. *)
From Stdlib Require Import List String Bool ZArith.
From Nanofil Require Import Term Maps Semantics Cfg.
From Backend Require Import Pizlonate TermCfg Promote Copy GetterSource GetterCopies.
From Opt Require Import Provenance OptIr Simplify Opt.
From Frontend Require Import CKeys COptFunctions CGetterInput CGlobalTerms CGlobalCode CGlobalCopy CGlobalOptimizer
  CGlobalPrune CGlobalLive CGlobalMerge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Theorem simplify : simplification.
Proof.
  intros filc fn rs H. destruct fn as [| |f [|n [|lk [|r [|[| | |params] [|[| | |xs] [|]]]]]]|]; try exact I.
  cbn [simplify_context]. destruct (negb _); [exact I|]. destruct (map_option _ _) as [bs|] eqn:E; [|exact I].
  destruct (calls_setjmp _); [exact H|]. destruct (term_cfg _) as [g|]; [|exact I]. destruct (cfg_idoms _) as [idom|]; [|exact I].
  destruct (negb _); [exact H|]. unpack. pose proof (blocks xs _ ltac:(assumption) E) as B.
  remember (temp_classes params bs) as cls. pose proof (rounds 3 cls filc bs g idom rs B) as A.
  destruct (fold_rounds _ _ _ _ _ _ _) as [[bs1 r1]|]; [|exact I]. pose proof (dead bs1 r1 A) as D.
  destruct (dead_code _ _) as [[bs2 r2]|]; [|exact I]. pose proof (merge bs2 r2 D) as M.
  destruct (merge_blocks _ _) as [[bs3 r3] merged].
  match goal with |- success _ (match ?pass with _ => _ end) =>
    assert (T : success bodies pass); [destruct merged; [apply CGlobalPrune.trivial; exact M|exact M]|destruct pass as [[out ctx]|]; [|exact I]] end.
  unfold result. cbn [success fst]. assemble. exact (encode out T).
Qed.

Theorem all_levels level : requirements level.
Proof.
  unfold requirements. destruct (optimization_passes level); [|exact I]. apply Forall_forall.
  intros [| |prep attrs| | | |] _; try exact I; try exact simplify. destruct prep; [exact simplify|exact I].
Qed.

Theorem optimized level m dst : named m -> program m -> optimize level m = Some dst -> source atom (needed true) dst.
Proof. exact (CGlobalOptimizer.optimized level m dst (all_levels level)). Qed.
