(** We prove that the register emitter preserves the order
    of access sites. Selecting a combined instruction skips
    one index, and folding a comparison into the terminator
    can remove a suffix. The retained indices still increase
    strictly from the start of the block to its end. *)

From Stdlib Require Import List ZArith Lia Sorting.Sorted.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Amd64StaticUsesSelect.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The selector's accumulator

    The selector prepends instructions as it goes. Each
    index in this reversed list falls below the current
    counter. The new instruction has a larger index than
    each of its predecessors. *)

Local Definition later (e d : einst) := last_index d < last_index e.
Local Definition ordered_below i acc :=
  StronglySorted later acc /\ forall ei, In ei acc -> last_index ei < i.

Local Lemma insert_below i j ei acc :
  i <= last_index ei < j -> ordered_below i acc -> ordered_below j (ei :: acc).
Proof.
  intros Bounds (Sorted & Below). split.
  - constructor; [exact Sorted|]. apply Forall_forall. intros d InAcc.
    unfold later. specialize (Below d InAcc). lia.
  - intros d [<-|InAcc]; [lia|]. specialize (Below d InAcc). lia.
Qed.

Local Lemma sorted_instructions reads ps i acc :
  ordered_below i acc -> StronglySorted later (build_einsts_rev reads i ps acc).
Proof.
  revert ps i acc. fix IH 1.
  intros [|first tail] i acc Below; [exact (proj1 Below)|].
  pose proof (insert_below i (i+1) (EPlain i first) acc
    ltac:(cbn [last_index]; lia) Below) as Next.
  destruct tail as [|second rest] eqn:Tail; [exact (proj1 Next)|].
  cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) as [ei|] eqn:Fuse.
  - apply (IH rest). apply (insert_below i); [|exact Below].
    rewrite (Amd64StaticUsesSelect.last_combined _ _ _ _ _ _ Fuse). lia.
  - specialize (IH tail _ _ Next). now rewrite Tail in IH.
Qed.

Local Definition earlier (e d : einst) := last_index e < last_index d.

Local Lemma reverse_order es :
  StronglySorted later es -> StronglySorted earlier (rev es).
Proof.
  intro Sorted. induction Sorted as [|e es Sorted IH Front]; [constructor|].
  assert (All : forall d, In d (rev es) -> earlier d e).
  { intros d Seen. apply in_rev in Seen. exact (proj1 (Forall_forall _ _) Front d Seen). }
  cbn [rev]. clear Front Sorted. revert All IH. generalize (rev es).
  induction l as [|d ds Next]; intros All IH.
  - repeat constructor.
  - inversion IH as [|? ? Tail Head]; subst. constructor.
    + apply Next; [|exact Tail]. intros v Seen. apply All. now right.
    + apply Forall_forall. intros v Seen. apply in_app_iff in Seen as [InTail|[<-|[]]].
      * exact (proj1 (Forall_forall _ _) Head _ InTail).
      * apply All. now left.
Qed.

Local Lemma sorted_tail e es :
  StronglySorted later (e :: es) -> StronglySorted later es.
Proof. now inversion 1. Qed.

Theorem selected_order reads b :
  StronglySorted earlier (eb_insts (build_eblock reads b)).
Proof.
  pose proof (sorted_instructions reads (pb_insts b) 0 [] ltac:(split; [constructor|contradiction]))
    as Sorted.
  unfold build_eblock. remember (build_einsts_rev reads 0 (pb_insts b) []) as eis.
  repeat match goal with
  | |- StronglySorted _ (eb_insts (match ?t with _ => _ end)) => destruct t
  end.
  all: cbn [eb_insts]; unfold rev'; rewrite <- rev_alt; apply reverse_order.
  all: first [exact Sorted|exact (sorted_tail _ _ Sorted)|
               exact (sorted_tail _ _ (sorted_tail _ _ Sorted))].
Qed.

(** ## The lines between two indices

    We count the instructions emitted before each selected
    index. When the first search succeeds, the prefix for
    every larger index contains the first instruction and
    all the lines before it. *)

Local Open Scope nat_scope.

Lemma search_split es idx ei :
  nth_error es (length (before_index idx es)) = Some ei ->
  last_index ei = idx /\ exists rest, es = before_index idx es ++ ei :: rest.
Proof.
  induction es as [|e es IH]; [discriminate|].
  cbn [before_index]. destruct (last_index e =? idx)%Z eqn:Here.
  - intro At. injection At as ->. split; [now apply Z.eqb_eq|]. exists es. reflexivity.
  - intro At. destruct (IH At) as (Index & tail & Split).
    split; [exact Index|]. exists tail. cbn [app]. now f_equal.
Qed.

Lemma search_length (emit : einst -> list line) es idx ei :
  nth_error es (length (before_index idx es)) = Some ei ->
  length (flat_map emit (before_index idx es)) + length (emit ei)
    <= length (flat_map emit es).
Proof.
  intro At. destruct (search_split _ _ _ At) as (_ & rest & Split).
  rewrite (f_equal (flat_map emit) Split) at 1.
  rewrite flat_map_app, length_app. cbn [flat_map]. rewrite length_app. lia.
Qed.

Lemma search_order (emit : einst -> list line) es i j ei :
  StronglySorted earlier es -> (i < j)%Z ->
  nth_error es (length (before_index i es)) = Some ei ->
  length (flat_map emit (before_index i es)) + length (emit ei)
    <= length (flat_map emit (before_index j es)).
Proof.
  intros Sorted Before. induction Sorted as [|e es Sorted IH First]; [discriminate|].
  cbn [before_index]. destruct (last_index e =? i)%Z eqn:This.
  - apply Z.eqb_eq in This. assert (Diff : (last_index e =? j)%Z = false) by (apply Z.eqb_neq; lia).
    rewrite Diff.
    intro At. injection At as ->. cbn [flat_map length]. rewrite length_app. lia.
  - cbn [length nth_error]. intro At.
    destruct (last_index e =? j)%Z eqn:Next.
    + destruct (search_split _ _ _ At) as (Index & tail & Split).
      assert (Seen : In ei es) by (rewrite Split; apply in_or_app; right; now left).
      pose proof (proj1 (Forall_forall _ _) First ei Seen) as Order.
      unfold earlier in Order. apply Z.eqb_eq in Next. lia.
    + specialize (IH At). cbn [flat_map]. rewrite !length_app. lia.
Qed.
