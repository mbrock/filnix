(** The helper maps agree even when only one file can call the library.
    A cold call can exhaust memory without obliging the other file to
    allow this stop. *)
From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Layout Amd64Word Amd64Memory Amd64Machine Amd64Flow Amd64Checks
  Amd64Step Amd64AuditTransfer SelectRuntime SelectRep SelectTerms Gimso SelectImportedExample ViewFiles.
Import ListNotations PublishedData.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Lemma keys i n r : data_cache (w i) n = Some r -> n = key \/ n = lib \/ n = str \/ n = spare.
Proof.
  change (data_cache (w i)) with (rows i). unfold rows.
  destruct (name_eqb n key) eqn:A; [apply term_eqb_eq in A; auto|].
  destruct (name_eqb n lib) eqn:B; [apply term_eqb_eq in B; auto|].
  destruct (name_eqb n str) eqn:C; [apply term_eqb_eq in C; auto|].
  destruct (name_eqb n spare) eqn:D; [apply term_eqb_eq in D; auto|discriminate].
Qed.
Lemma shared s v : call_helper (rt src) s v = call_helper (rt dst) s v /\
  helper_stop (rt src) s v = helper_stop (rt dst) s v.
Proof. split; reflexivity. Qed.
Lemma stops : valid_call (w src) library cold /\ borrows (w src) caller library cold /\
  imported_data (w src) lib = Some (Cache 800 96,false) /\ imported_data (w dst) lib = None /\
  ~ valid_call (w dst) library cold /\ call_helper (rt src) library cold = None /\
  helper_stop (rt src) library cold = Some Exhausted.
Proof. repeat split. intros [Bad _]. discriminate. Qed.
Lemma links i : data_links (w i) (rt i).
Proof.
  intros n g flag E. destruct (keys _ _ _ E) as [->|[->|[->| ->]]]; both i;
    vm_compute in E; injection E as <- <-.
  2,4,5,6,7,8: vm_compute; easy.
  - split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
    exists warm,warm,obj. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; vm_compute; easy|easy].
  - split; [vm_compute; easy|]. split; [reflexivity|]. split; [reflexivity|].
    exists answer,answer,(mkRegion (global_id 96) 112 GlobalData Live).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [constructor; vm_compute; easy|easy].
Qed.
Lemma honest_views i : honest (w i) (rt i).
Proof.
  constructor; try (unfold contract; intros; discriminate); try (intros ? ? _; reflexivity).
  - apply links.
  - intros n which o info E. both i; destruct E as [E|[E|[E|[E|[]]]]]; try discriminate;
      injection E as A B C D; subst; vm_compute; easy.
  - both i; vm_compute; reflexivity.
  - intros n g flag Found name v t [_ [-> ->]]. both i; discriminate.
  - intros v m [Map _]. exists 32. split; [both i; vm_compute; reflexivity|]. split; [vm_compute; easy|exact Map].
  - intros name Report v t [_ [-> _]]. unfold reporter in Report. repeat destruct Report as [Bad|Report]; try discriminate. contradiction.
  - intros name Partial v t [_ [-> _]]. unfold partial in Partial. repeat destruct Partial as [Bad|Partial]; try discriminate. contradiction.
  - intros c name v t Input _ Call. apply checked_valid in Input as [_ [-> ->]]. discriminate.
  - intros c name v t Input _ Call. apply checked_valid in Input as [_ [-> ->]]. discriminate.
  - intros name v Input _ _. apply checked_valid in Input as [_ [-> _]]. exists Exhausted. reflexivity.
  - intros name v why Input _ Stop. apply checked_valid in Input as [H [-> _]]. injection Stop as <-. both i; [now right|discriminate].
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [_ [Bad _]]. discriminate.
  - unfold atomic_update. intros c v K m ro arrays b p Input. apply checked_valid in Input as [_ [Bad _]]. discriminate.
  - intros name c v K m ro arrays [_ [Bad _]]. discriminate.
Qed.
