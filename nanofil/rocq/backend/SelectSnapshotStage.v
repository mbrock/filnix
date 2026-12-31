(** The adapter reserves space and writes overflow words below its
    saved registers. These writes preserve the [[snapshot]] and the
    header that tells the adapter where to find pointer bounds. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Amd64Word Amd64Memory Amd64Machine Amd64File
  Located Gimso SelectRep SelectFootprint SelectRetained SelectOutgoing SelectSnapshotLoad SelectSnapshotLayout
  SelectSnapshotStack SelectSnapshotPredict SelectSnapshotHeader SelectSnapshotWords SelectVariadicStep.
From Backend Require SelectRuntime.
Import ListNotations.
Local Open Scope Z_scope.

Definition staged k ws zs v b := stacked k ws zs (opened v b).

Lemma stage_by {rt code} (a : addresses rt code) w md c (lo : layout) l v b k ws zs K ro arrays m xs :
  let s := call_machine c in let t := staged k ws zs v b in
  preservation w md c -> retained_on w md c l v K ro arrays -> backed c v ->
  lc_mem l = promoted m xs b -> (xs <> [] -> fresh m (packet_request xs) b) ->
  (xs <> [] -> K (Memory.new_id m b) /\ ro (Memory.new_id m b) = true) -> get_reg S64 RAX v = b ->
  (k <= 64)%nat -> 504 <= stack v <= stack s -> limit s - stack_slack <= stack v - 504 ->
  length ws = length zs -> length zs = spills k -> Forall (fun z => wrap S64 z = z) zs ->
  retained_on w md c l t K ro arrays /\ stack t = stack v - pop k /\ mapped t = mapped v /\
  (forall p, p < stack t \/ stack v <= p -> bytes t p = bytes v p) /\
  stack_values t (stack t) zs /\ get_reg S64 R12 t = b /\
  (xs <> [] -> get_reg S64 R13 t = Amd64Aux.aux_address (Amd64Machine.bytes t) b) /\
  forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r t = get_reg S64 r v.
Proof.
  intros s t Ready Held Back Mem Fresh Root A Fit Range Floor Len Count Wide.
  destruct (fields _ _ A) as (B & M & Base & Aux & Reg).
  assert (SP : stack (opened v b) = stack v) by (apply Reg; discriminate).
  destruct (outcome _ _ _ _ _ _ _ (allocate a c lo l k (opened v b) Fit ltac:(lia)))
    as (u & Image & Pos & MapB & MapM & _ & Saved).
  destruct (SelectSnapshotStack.write ws zs 0 u Len Wide) as (Map & Keep & Same & Words).
  assert (Image' : written ws zs 0 u = t) by (unfold t,staged,stacked; now rewrite <- Image,written_bare).
  rewrite Image' in Map,Keep,Same,Words. rewrite SP in Pos. rewrite MapM,M in Map.
  assert (At : stack t = stack u) by (apply Keep; cbn; intuition discriminate).
  pose proof (pop_size k Fit) as Size.
  assert (Outside : forall p, p < stack t \/ stack v <= p -> bytes t p = bytes v p).
  { intros p Away. now rewrite Same,MapB,B by lia. }
  assert (State : retained_on w md c l t K ro arrays).
  { apply (retained_change_by _ _ _ _ _ t _ _ _ Ready Held Map). intros p Away. fold s in Away.
    now rewrite Map,Outside by lia. }
  split; [exact State|]. split; [lia|]. split; [exact Map|]. split; [exact Outside|].
  split; [rewrite At; now rewrite Z.add_0_r in Words|].
  split; [rewrite Keep,Saved by (cbn; intuition discriminate); exact Base|]. split.
      * intro Ne. destruct (Root Ne) as [Member _]. pose proof (Fresh Ne) as Grant.
        pose proof (found m xs b Grant Ne) as Region. rewrite <- Mem in Region.
        pose proof (proj2 (array_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) _ _ Member Region)) as Old.
        pose proof (proj2 (array_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) _ _ Member Region)) as New.
        rewrite Keep,Saved by (cbn; intuition discriminate).
        rewrite (Aux ltac:(destruct Grant as [[Low _] _]; lia)). exact (eq_trans Old (eq_sym New)).
      * intros r SP' X Y Z. rewrite Keep,Saved by (cbn; intuition congruence). now apply Reg.
Qed.

Definition stage {rt code} (a : addresses rt code) w md c lo l v b k ws zs K ro arrays m xs
    (ready : SelectRuntime.ready w md c) :=
  stage_by a w md c lo l v b k ws zs K ro arrays m xs (fixed_preservation w md c ready).
