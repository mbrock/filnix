(** We prove that two different [[raw-access|raw accesses]]
    in one function occupy disjoint intervals of assembly
    lines. Their starting lines increase strictly, even
    when both accesses reuse the same [[check]] and emit
    identical instructions.

    The line numbers count from the start of the function.
    Two accesses in different functions can therefore have
    the same line numbers. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Compile
  Amd64Access Amd64Guarded Amd64LoopGuard Amd64PointerReadAttemptEntry
  Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePointer
  Amd64ScalarMove Amd64LocalAccessGuard Amd64StaticUsesMap
  Amd64StaticUsesMappedX87 Amd64StaticUsesMappedReuse Amd64StaticUsesMapped
  Amd64StaticUsesLookup Amd64StaticUsesReport Amd64StaticUsesReasons
  Amd64StaticUsesIntervals.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Every site occupies at least one line

    Each paired site includes a guard. A reused site
    contains an address calculation or the instructions
    that read a pointer and its shadow entry. *)

Local Lemma load_length em p : length (reuse_load em p) = 1.
Proof.
  destruct em as [rc|cx], p as [n|v|g]; try reflexivity.
  - cbn [reuse_load rload class_half]. destruct (nm_find n (rc_reg rc)); [reflexivity|].
    unfold with_slot. destruct (slot _ _); reflexivity.
  - cbn [reuse_load rload class_half load_const_reg].
    repeat match goal with
    | |- length (if ?cond then _ else _) = _ => destruct cond
    end; reflexivity.
  - cbn [reuse_load load class_half]. unfold with_slot. destruct (slot _ _); reflexivity.
Qed.

Local Lemma setup_positive em p delta :
  0 < length (reuse_setup em p delta).
Proof.
  unfold reuse_setup. destruct (reuse_reg em p); [apply Nat.lt_0_succ|].
  rewrite length_app, load_length. lia.
Qed.

Local Lemma reuse_positive code pc em b i ac p x need raw q :
  access_place ac = AtValue p ->
  reuse_at_line code pc em b i ac p x need raw q ->
  0 < length (reuse_lines em b i ac).
Proof.
  intros Place Attempt.
  destruct Attempt as [z Scalar|d delta ->|Extended].
  - rewrite (scalar_reuse_lines em b i _ _ _ Place Scalar), length_app.
    pose proof (setup_positive em p (Fuse.access_offset ac)). lia.
  - destruct (reuse_read_lines em b i p d delta) as (rest & Lines).
    rewrite Lines. unfold read_region. rewrite !length_app. cbn [length]. lia.
  - rewrite (extended_reuse_lines em b i _ _ _ _ Place Extended), length_app.
    pose proof (setup_positive em p (Fuse.access_offset ac)). lia.
Qed.

Lemma reason_positive md f code pc lines b k raw rest q x off need tag :
  reported_reason md f code pc lines b k raw rest q x off need tag ->
  0 < length lines.
Proof.
  intros Reason. destruct Reason as
    [j test v n r al side tag em setup ac i start guard first body _ _ _ _ _ _ _ ->
    |j id start n r al rc obj ac i em guard first body _ _ _ _ _ Slot _ ->
    |live fa em ac p once i _ _ _ _ _ Place _ -> Attempt].
  - assert (Guard : 0 < length guard).
    { unfold guard. destruct side as [[|]|]; apply Nat.lt_0_succ. }
    rewrite !length_app. lia.
  - rewrite length_app. unfold guard. rewrite (local_guard_length _ _ _ _ _ _ _ _ _ Slot).
    lia.
  - exact (reuse_positive _ _ _ _ _ _ _ _ _ _ _ Place Attempt).
Qed.

(** ## Two entries from the same function

    Both positions select the same function item and the
    same lowered plan. We compare the prefixes in that
    plan and count the lines in each printed sequence. *)

Theorem operands_disjoint md outputs item ordinal k f b raw rest q x off need pc lines
    next k' f' b' raw' rest' q' x' off' need' pc' lines' :
  raw_at md item ordinal k f b raw rest q x off need ->
  located_operand md outputs item ordinal k f b raw rest q x off need pc lines ->
  raw_at md item next k' f' b' raw' rest' q' x' off' need' ->
  located_operand md outputs item next k' f' b' raw' rest' q' x' off' need' pc' lines' ->
  ordinal < next \/ ordinal = next /\ k < k' ->
  pc < pc' /\ pc + length lines <= pc'.
Proof.
  intros (Fn & Block & Here & Raw) First (Fn' & _) Second Order.
  destruct (located_reason _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ First)
    as (code & _ & _ & Reason).
  pose proof (reason_positive _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reason) as Positive.
  destruct First as (pl & _ & _ & Lowered & Located & _).
  destruct Second as (pl' & _ & _ & Lowered' & Located' & _).
  rewrite Fn in Fn'. injection Fn' as <-.
  rewrite Lowered in Lowered'. injection Lowered' as <-.
  pose proof (locations_disjoint _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Block Here Raw Located Located' Order). lia.
Qed.

Theorem proof_map_disjoint md outputs item ordinal k tag pc text next k' tag' pc' text' :
  mapped_positions md outputs ->
  In (item,ordinal,k,tag,pc,text) (proof_map md) ->
  In (item,next,k',tag',pc',text') (proof_map md) ->
  ordinal < next \/ ordinal = next /\ k < k' ->
  pc < pc' /\ pc + length text <= pc'.
Proof.
  intros Sites First Second Order.
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Sites First) as
    (f & b & raw & rest & q & x & off & need & lines & At & Here & _ & _ & ->).
  destruct (proof_map_sound _ _ _ _ _ _ _ _ Sites Second) as
    (g & d & op & tail & p & y & delta & r & body & At' & There & _).
  rewrite length_map. eapply operands_disjoint; [exact At|exact Here|exact At'|exact There|exact Order].
Qed.

Theorem lookup_disjoint md outputs item ordinal k pc lines next k' pc' lines' :
  mapped_positions md outputs ->
  lookup_operand md item ordinal k = Some (pc,lines) ->
  lookup_operand md item next k' = Some (pc',lines') ->
  ordinal < next \/ ordinal = next /\ k < k' ->
  pc < pc' /\ pc + length lines <= pc'.
Proof.
  intros Sites First Second Order.
  destruct (lookup_sound _ _ _ _ _ _ _ Sites First) as
    (f & b & raw & rest & q & x & off & need & At & Here).
  destruct (lookup_sound _ _ _ _ _ _ _ Sites Second) as
    (g & d & op & tail & p & y & delta & r & At' & There).
  eapply operands_disjoint; [exact At|exact Here|exact At'|exact There|exact Order].
Qed.
