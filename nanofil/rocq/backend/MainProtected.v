(** The first shadow points back to the argument vector. The second
    shadow is empty. Neither word can name an unregistered header. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64Published
  SelectRep SelectFootprint SelectRuntime SelectHeap.
From Backend Require Import MainFiles MainReplay MainCells MainRoots MainSpace MainHeap MainTables.
From Backend Require PlainHandles.
Local Open Scope Z_scope.

Lemma outside K x : protected_word W0 initial K mem0 (arrays_of initial) initial x ->
  (forall i, K i -> keep i) -> ~ area x.
Proof.
  intros R Sub. unfold area. destruct R as [X|M|F|n g flag C|g Pg|u i r a lw C Ki At P _ E No X].
  - change (98304 <= x < 132432 \/ 128 <= x < 152 \/ 256 <= x < 768) in X. lia.
  - pose proof (meta _ M). lia.
  - destruct F as (p & o & L & B & [[X|(i & I & X)]|(q & S & X)]);
      destruct (one _ _ L) as [-> ->]; [lia|apply slot0 in I;lia|].
    pose proof (storage_floor initial 132432 132504 3200 q 132432 (Z.le_refl _) ltac:(lia) S). lia.
  - discriminate.
  - contradiction.
  - pose proof (Sub _ Ki) as Eq. change (i = argv) in Eq. subst i.
    destruct (only mem0 _ _ eq_refl At) as [_ ->].
    change (lw = resolved u (read_at S64 (bytes u) (12416+(a-12288)))) in E.
    assert (Same : read_at S64 (bytes u) (12416+(a-12288)) = read_at S64 (bytes initial) (12416+(a-12288))).
    { apply read_at_agree. intros j J. change (0 <= j < 8) in J. apply C.
      pose proof (positions _ P). set (y := 12416+(a-12288)+j).
      change (~ (98304 <= y < 132424 \/ 144 <= y < 152 \/ 256 <= y < 768)). lia. }
    rewrite Same in E. destruct (positions _ P) as [->| ->].
    + exfalso. apply No. exists argv,region0. split; [now rewrite E|now split].
    + change (lw = 0) in E. lia.
Qed.
Lemma apart : protected_apart W0 initial keep mem0 (arrays_of initial) initial.
Proof.
  intros x X i r Hi At. change (i = argv) in Hi. subst i. destruct (only mem0 _ _ eq_refl At) as [_ ->].
  pose proof (outside _ _ X (fun _ h => h)) as A. unfold area in A.
  split; [change (x < 12288-16 \/ 12304 <= x);lia|]. split.
  - intros [_ Y]. change (12416 <= x < 12416+16) in Y. lia.
  - intros a q Box. exfalso. eapply no_box; [|exact Box]. intros y Y. split; [reflexivity|].
    change ((y <? 2^47-16) = true). apply Z.ltb_lt. unfold area in Y. lia.
Qed.
Lemma ref lw c : shadow_ref keep mem0 (arrays_of initial) initial lw c ->
  (lw = 12288 /\ c = Obj argv) \/ (lw = 0 /\ c = CNone).
Proof.
  intros (i & r & a & -> & At & P & _ & <- & <-). destruct (only mem0 _ _ eq_refl At) as [_ ->].
  destruct (positions _ P) as [->| ->]; [left|right]; now split.
Qed.
Lemma rules : shadow_rules W0 initial keep mem0 (arrays_of initial) initial.
Proof.
  apply PlainHandles.plain_shadow. split.
  - intros lw i flag R. destruct (ref _ _ R) as [[-> E]|[_ E]]; unfold object_cap in E; destruct flag; try discriminate.
    injection E as ->. split; [intros N; contradiction N;reflexivity|]. intro Eq. split; [reflexivity|]. split.
    + intros x X Word. apply (outside _ _ Word ltac:(intros;contradiction)). left. lia.
    + split.
      * intros d c D NE. destruct (ref _ _ D) as [[-> _]|[-> _]]; change (Values.addr argv) with 12288 in *; lia.
      * split; [intros d r ->;easy|]. intros d f D. destruct (ref _ _ D) as [[_ E]|[E _]]; [|discriminate].
        unfold object_cap in E. destruct f; congruence.
  - split; intros lw n R; destruct (ref _ _ R) as [[_ E]|[_ E]]; discriminate.
Qed.
