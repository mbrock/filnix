(** A rule for an emitted instruction may need the validator's facts
    about its source. We trace a plain instruction back through the
    groups that the compiler selected, then undo preparation. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax.
From Backend Require Import Plan Fuse Layout Regs Amd64Survives SelectLayout SelectWindows.
Import ListNotations.

Lemma block_source sy f pl eb : Abi.lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> exists b gs, In b (fn_blocks f) /\ aligned pl b eb gs.
Proof.
  intro L. pose proof (lower_aligned _ _ _ L) as A. unfold aligned_function in A.
  clear L. induction A as [|b e bs es [gs Align] More IH]; [contradiction|].
  intros [<-|H].
  - exists b,gs. split; [now left|exact Align].
  - destruct (IH H) as (c & groups & Member & Aligned). exists c,groups. split; [now right|exact Aligned].
Qed.

Lemma plain_source sy f pl eb idx i : Abi.lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  exists b raw, In b (fn_blocks f) /\ In raw (b_insts b) /\ prepared_check raw = i.
Proof.
  intros L B Op. destruct (block_source _ _ _ _ L B) as (b & gs & Member & _ & _ & Src & Code & _ & _ & Groups).
  rewrite Code in Op. pose proof (intervals_cover gs Groups) as Cover.
  assert (Here : In i (prepared_insts (flat_map source gs))).
  { clear -Cover Op. induction Cover as [|xs y rest ys Chunk More IH]; [contradiction|].
    apply in_app_iff. destruct Op as [->|H].
    - left. rewrite (plain_chunk _ _ _ Chunk). now left.
    - right. exact (IH H). }
  apply in_flat_map in Here as (raw & InRaw & Prepared).
  exists b,raw. split; [exact Member|]. split; [rewrite Src; apply in_app_iff; now left|].
  destruct raw; try contradiction; destruct Prepared as [Eq|[]]; exact Eq.
Qed.

(** Preparation can replace a guard with a check. It never creates
    a select, even when its result has the guard class. *)
Lemma select_source sy f pl eb idx d k args : Abi.lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain (Let d k Select args)))) (eb_insts eb) ->
  exists b, In b (fn_blocks f) /\ In (Let d k Select args) (b_insts b).
Proof.
  intros L B I. destruct (plain_source _ _ _ _ _ _ L B I) as (b & raw & Member & Here & Eq).
  exists b. split; [exact Member|]. unfold prepared_check in Eq.
  repeat match type of Eq with
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; now rewrite <- Eq.
Qed.
