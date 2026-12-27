(** Each instruction gets a point in the frame allocator's scan.
    Its inputs and outputs all count at that point. A block
    also contributes a point for its phis and one for its jump. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps Validate.
From Backend Require Import Plan Fuse Liveness FrameSlots Abi
  Amd64AllocatedFrame Amd64AllocatedTouches.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Counting points

    The first point belongs to the parameters. We locate an
    instruction by counting the points in preceding blocks and
    the earlier instructions in its own block. *)

Fixpoint block_points bs :=
  match bs with
  | [] => 0
  | b :: rest => 2 + Zlength (fb_insts b) + block_points rest
  end.

Local Lemma advance_insts ins p acc :
  fst (inst_touches ins p acc) = p + Zlength ins.
Proof.
  revert p acc. induction ins as [|i ins IH]; intros p acc.
  - cbn [inst_touches fold_left fst]. now rewrite Z.add_0_r.
  - cbn [inst_touches fold_left fst snd]. unfold inst_touches in IH.
    rewrite IH, !Zlength_correct. cbn [length]. rewrite Nat2Z.inj_succ. lia.
Qed.

Local Lemma preserve_insts ins p acc t :
  In t acc -> In t (snd (inst_touches ins p acc)).
Proof.
  revert p acc. induction ins as [|i ins IH]; intros p acc Here; [exact Here|].
  cbn [inst_touches fold_left fst snd]. apply IH. right. now right.
Qed.

Local Lemma preserve_blocks bs lin lout prev p acc t :
  In t acc -> In t (snd (block_touches bs lin lout prev p acc)).
Proof.
  revert prev p acc. induction bs as [|b bs IH]; intros prev p acc Here; [exact Here|].
  cbn [block_touches]. apply IH. right. right. apply preserve_insts. right. now right.
Qed.

Local Lemma skip_blocks pre rest lin lout prev p acc :
  exists prev' acc',
    block_touches (pre ++ rest) lin lout prev p acc =
    block_touches rest lin lout prev' (p + block_points pre) acc'.
Proof.
  revert prev p acc. induction pre as [|b pre IH]; intros prev p acc.
  - exists prev,acc. now rewrite Z.add_0_r.
  - cbn [app block_touches block_points].
    match goal with
    | |- context[block_touches (pre ++ rest) lin lout ?prev' ?p' ?acc'] =>
        destruct (IH prev' p' acc') as [out [tail Eq]]
    end.
    exists out,tail. rewrite Eq, advance_insts. f_equal. lia.
Qed.

(** The phi definitions precede the instructions. The jump sees
    the values in scope after the final instruction. *)
Definition block_point b n delta :=
  (delta = 0 /\ In n (map (fun ph => match ph with Phi d _ _ => d end) (fb_phis b))) \/
  (delta = 1 + Zlength (fb_insts b) /\ In n (jump_uses (fb_jump b))) \/
  exists pre i post, fb_insts b = pre ++ i :: post /\ delta = 1 + Zlength pre /\
    (In n (map fst (finst_defs i)) \/ In n (finst_uses i)).

Local Lemma inst_point pre i post p acc n :
  In n (map fst (finst_defs i)) \/ In n (finst_uses i) ->
  touched n (p + Zlength pre) (snd (inst_touches (pre ++ i :: post) p acc)).
Proof.
  intro Occurs. unfold inst_touches. rewrite fold_left_app.
  match goal with
  | |- context[fold_left ?step pre (p,acc)] =>
      change (fold_left step pre (p,acc)) with (inst_touches pre p acc)
  end.
  cbn [fold_left]. rewrite advance_insts.
  destruct Occurs as [Def|Use].
  - exists (map fst (finst_defs i)). split; [apply preserve_insts; now left|exact Def].
  - exists (finst_uses i). split; [apply preserve_insts; right; now left|exact Use].
Qed.

Lemma block_touch ps pre b rest lin lout n delta :
  block_point b n delta ->
  touched n (1 + block_points pre + delta)
    (touch_log ps (pre ++ b :: rest) lin lout).
Proof.
  intro Point. unfold touch_log.
  destruct (skip_blocks pre (b :: rest) lin lout [] 1 [(TouchPlain (map snd ps),0)])
    as [prev [acc ->]].
  set (p := 1 + block_points pre).
  enough (touched n (p + delta) (snd (block_touches (b :: rest) lin lout prev p acc)))
    as [ns [Here Member]].
  { exists ns. split; [destruct (existsb _ _); [now right|exact Here]|exact Member]. }
  cbn [block_touches].
  destruct Point as [[-> PhiDef]|[[-> Jump]|[left [i [right [Code [-> Name]]]]]]].
  - rewrite Z.add_0_r. eexists. split; [|exact PhiDef].
    apply preserve_blocks. right. right. apply preserve_insts. now left.
  - exists (jump_uses (fb_jump b)). split; [|exact Jump].
    apply preserve_blocks. right. left. rewrite advance_insts. f_equal. lia.
  - rewrite Code.
    match goal with
    | |- context[inst_touches _ _ ?start] =>
      destruct (inst_point left i right (p + 1) start n Name) as [ns [Here Member]]
    end.
    exists ns. split; [|exact Member]. apply preserve_blocks. right. right.
    now rewrite Z.add_assoc.
Qed.

Lemma parameter_touch ps bs lin lout n :
  In n (map snd ps) -> touched n 0 (touch_log ps bs lin lout).
Proof.
  intro Param. exists (map snd ps). split; [|exact Param].
  unfold touch_log. destruct (existsb _ _); [right|]; apply preserve_blocks; now left.
Qed.

(** ## Definitions in the frame

    Every name the frame allocator handles comes from a parameter,
    a phi or an instruction result. Even a result with no uses
    therefore has at least one point in its range. *)

Theorem definition_touch ps bs n :
  In n (map fst (frame_temps ps bs)) ->
  exists x, forall lin lout, touched n x (touch_log ps bs lin lout).
Proof.
  unfold frame_temps. rewrite map_app. intro Def.
  apply in_app_iff in Def as [Param|Body].
  - rewrite map_map in Param. exists 0. intros. now apply parameter_touch.
  - apply in_map_iff in Body as [pair [<- Def]].
    apply in_flat_map in Def as [b [Block Def]].
    apply in_split in Block as [pre [rest ->]].
    apply in_app_iff in Def as [PhiDef|InstDef].
    + exists (1 + block_points pre + 0). intros. apply block_touch.
      left. split; [reflexivity|]. apply in_map_iff in PhiDef as [[d k args] [<- Ph]].
      apply in_map_iff. exists (Phi d k args). auto.
    + apply in_flat_map in InstDef as [i [Here Dest]].
      apply in_split in Here as [left [right Eq]].
      exists (1 + block_points pre + (1 + Zlength left)). intros. apply block_touch.
      right. right. exists left,i,right. split; [exact Eq|]. split; [reflexivity|].
      left. now apply in_map.
Qed.
