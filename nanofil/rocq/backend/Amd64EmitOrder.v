(** The backend sorts temporary names before assigning
    frame slots. A function can define the same temporary
    many times. When its list is already in order, sorting
    only has to remove the adjacent duplicates.

    The proof follows the runs of the merge sort from
    oldest to newest. A merge of consecutive runs in
    that order simply appends them. *)

From Stdlib Require Import List Lia Sorting.Sorted.
From Backend Require Import Order.
Import ListNotations.
Local Open Scope list_scope.


Section SortedInput.
Context {A : Type} (cmp : A -> A -> comparison).

Definition in_order := StronglySorted (fun x y => cmp x y <> Gt).

Lemma in_order_split xs ys :
  in_order (xs ++ ys) -> in_order xs /\ in_order ys.
Proof.
  induction xs as [|x xs IH]; intro Both.
  - split; [constructor|exact Both].
  - apply StronglySorted_inv in Both as [Tail Rest].
    apply Forall_app in Rest as [Left _].
    destruct (IH Tail) as [L R]. split; [now constructor|exact R].
Qed.

Lemma merge_ordered xs ys :
  in_order (xs ++ ys) -> merge cmp xs ys = xs ++ ys.
Proof.
  unfold merge. induction xs as [|x xs IH]; intro Both.
  - destruct ys; reflexivity.
  - destruct ys as [|y ys]; [cbn [merge_steps List.length]; now rewrite app_nil_r|].
    apply StronglySorted_inv in Both as [Tail Rest].
    apply Forall_app in Rest as [_ Right]. apply Forall_inv in Right.
    cbn [merge_steps app List.length Nat.add]. destruct (cmp x y); [| |contradiction].
    all: f_equal; now apply IH.
Qed.

Fixpoint oldest (stack : list (option (list A))) :=
  match stack with
  | [] => []
  | None :: older => oldest older
  | Some xs :: older => oldest older ++ xs
  end.

Lemma oldest_push stack run :
  in_order (oldest stack ++ run) ->
  oldest (push_run cmp stack run) = oldest stack ++ run.
Proof.
  revert run. induction stack as [|[xs|] stack IH]; intros run Both; [reflexivity| |reflexivity].
  cbn [oldest push_run] in *. rewrite <- app_assoc in *.
  rewrite merge_ordered by (now apply in_order_split in Both as [_ ?]).
  now apply IH.
Qed.

Lemma merge_ordered_runs stack :
  in_order (oldest stack) -> merge_runs cmp stack = oldest stack.
Proof.
  induction stack as [|[xs|] stack IH]; intro Sorted; [reflexivity| |now apply IH].
  cbn [oldest merge_runs] in *.
  rewrite IH by (now apply in_order_split in Sorted as [? _]).
  now apply merge_ordered.
Qed.

Theorem msort_ordered xs :
  in_order xs -> msort cmp xs = xs.
Proof.
  intro Sorted. unfold msort.
  enough (Runs : forall stack, in_order (oldest stack ++ xs) ->
    merge_runs cmp (fold_left (fun st x => push_run cmp st [x]) xs stack) =
      oldest stack ++ xs) by exact (Runs [] Sorted).
  clear Sorted. induction xs as [|x xs IH]; intros stack Both.
  - rewrite app_nil_r in *. now apply merge_ordered_runs.
  - cbn [fold_left]. change (x :: xs) with ([x] ++ xs) in Both.
    rewrite app_assoc in Both. pose proof (proj1 (in_order_split _ _ Both)) as Prefix.
    rewrite IH, oldest_push by (rewrite ?oldest_push; assumption).
    now rewrite <- app_assoc.
Qed.

End SortedInput.
