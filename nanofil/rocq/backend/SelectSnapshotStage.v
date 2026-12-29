(** The adapter can reserve space and write two words below its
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

Definition staged k v b := stacked k (opened v b).

Lemma stage {rt code} (a : addresses rt code) w md c (lo : layout) l v b k K ro arrays m xs :
  let s := call_machine c in let t := staged k v b in
  SelectRuntime.ready w md c -> retained_on w md c l v K ro arrays -> backed c v ->
  lc_mem l = promoted m xs b -> (xs <> [] -> fresh m (packet_request xs) b) ->
  (xs <> [] -> K b /\ ro b = true) -> get_reg S64 RAX v = b ->
  (k <= 4)%nat -> 24 <= stack v <= stack s -> limit s - stack_slack <= stack v - 24 ->
  retained_on w md c l t K ro arrays /\ stack t = stack v - pop k /\ mapped t = mapped v /\
  (forall p, p < stack t \/ stack v <= p -> bytes t p = bytes v p) /\
  stack_values t (stack t) (repeat b (spills k)) /\ get_reg S64 R12 t = b /\
  (xs <> [] -> get_reg S64 R13 t = arrays_of t b) /\
  forall r, r <> RSP -> r <> RAX -> r <> R12 -> r <> R13 -> get_reg S64 r t = get_reg S64 r v.
Proof.
  intros s t Ready Held Back Mem Fresh Root A Fit Range Floor.
  destruct (fields _ _ A) as (B & M & Base & Aux & Reg).
  assert (SP : stack (opened v b) = stack v) by (apply Reg; discriminate).
  destruct (outcome _ _ _ _ _ _ _ (stack_pair a c lo l w md Ready k (opened v b) Fit
    ltac:(unfold backed; now rewrite M) ltac:(fold s; lia) ltac:(fold s; lia)))
    as (u & Image & Pos & Map & Keep & Same & Words).
  rewrite SP in Pos,Same. rewrite M in Map. rewrite Base in Words. unfold t,staged in *. rewrite <- Image.
  assert (Size : 0 <= pop k <= 16) by (unfold pop; destruct (Nat.eqb _ _); lia).
  assert (State : retained_on w md c l (bare u) K ro arrays).
  { apply (retained_change _ _ _ _ _ (bare u) _ _ _ Ready Held Map). intros p Away. fold s in Away.
    change (bytes u p = bytes v p /\ mapped u p = mapped v p). now rewrite Map,Same,B by lia. }
  split; [exact State|]. split; [exact Pos|]. split; [exact Map|]. split.
  - intros p Away. change (bytes u p = bytes v p). now rewrite Same,B by exact Away.
  - split.
    + change (stack_values (bare u) (stack u) (repeat b (spills k))).
      clear -Words. revert Words. generalize (stack u). induction (repeat b (spills k)); cbn [stack_values]; intuition.
    + split; [change (get_reg S64 R12 u = b); rewrite Keep by (cbn; intuition discriminate); exact Base|]. split.
      * intro Ne. destruct (Root Ne) as [Member _]. pose proof (Fresh Ne) as Grant.
        pose proof (found m xs b Grant Ne) as Region. rewrite <- Mem in Region.
        pose proof (proj2 (array_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ Held) _ _ Member Region)) as Old.
        pose proof (proj2 (array_on _ _ _ _ _ (retained_heap _ _ _ _ _ _ _ _ State) _ _ Member Region)) as New.
        change (get_reg S64 R13 u = arrays_of (bare u) b). rewrite Keep by (cbn; intuition discriminate).
        rewrite (Aux ltac:(destruct Grant as [[Low _] _]; lia)). exact (eq_trans Old (eq_sym New)).
      * intros r SP' X Y Z. change (get_reg S64 r u = get_reg S64 r v).
        rewrite Keep by (cbn; intuition congruence). now apply Reg.
Qed.
