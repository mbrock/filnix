(** A [[span_test]] asks whether two addresses enclose a nonempty
    interval inside an object. The collector can redirect a freed
    pointer to a different [[lower]], but neither empty object can
    contain such an interval. *)

From Stdlib Require Import ZArith Bool Lia.
From Nanofil Require Import Syntax Values Memory Ops Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Step Amd64Checks Amd64NativeHeap
  SelectFootprint SelectScalar.
Local Open Scope Z_scope.

Definition span_bit (base stop low high : Z) :=
  if (base <=? low) && (low <? high) && (high <=? stop) then 1 else 0.

Lemma empty_span b low high : span_bit b b low high = 0.
Proof.
  unfold span_bit. destruct (_ && _ && _) eqn:E; [|reflexivity].
  rewrite !andb_true_iff, Z.ltb_lt, !Z.leb_le in E. lia.
Qed.

Definition probe v lw x lo hi := if lw =? 0 then 0 else
  span_bit lw (read_at S64 (bytes v) (lw-16)) (raw_address x lo) (raw_address x hi).

Lemma probe_agrees K m ro arrays v lw cap x lo hi :
  heap_on K m ro arrays v -> lower_on K m ro v lw cap ->
  (lw <> 0 -> accessible S64 (lw-16) v = true) /\
  op_res (SpanTest lo hi) W (WPtr (mkPtr x cap) :: nil) m =
    Some (OpRes (RVal (WInt (probe v lw x lo hi))) m).
Proof.
  intros Heap Root. destruct (lower_range_on _ _ _ _ _ _ _ Heap Root) as [[-> ->]|[Range Nonempty]].
  { split; [congruence|reflexivity]. }
  unfold probe. rewrite (proj2 (Z.eqb_neq lw 0) ltac:(lia)).
  destruct Root as [[[R [Bad|Kept]]|(b & obj & Found & Dead & End & -> & Cases)]|[(f & -> & _ & _ & M & W & _)|[(d & -> & -> & _ & _ & M & W & _)|(k & i & -> & -> & Held)]]]; [contradiction| | | | |].
  4: { split; [auto|]. now rewrite W,empty_span. }
  4: { destruct (special_headers _ _ _ _ _ Heap _ _ Held) as [(_ & M & W & _) _].
       split; [auto|]. now rewrite W,empty_span. }
  3: { split; [auto|]. now rewrite W,empty_span. }
  - inversion R as [|base obj Found]; subst; [contradiction|].
    destruct Kept as (i & Eq & Kept). assert (i = base) by (unfold object_cap in Eq; destruct (ro base),(ro i); congruence). subst i.
    pose proof (headers_on _ _ _ _ _ Heap _ _ Kept Found) as H.
    split; [intros; exact (end_mapped _ _ _ _ H)|].
    pose proof (end_word _ _ _ _ H) as Upper. cbn [bytes set_reg] in Upper. rewrite Upper.
    unfold object_cap. destruct (ro base); cbn -[object_region raw_address]; rewrite Found; reflexivity.
  - destruct Cases as [[-> H]|[_ [H _]]]; split; try (intros; exact (end_mapped _ _ _ _ H)).
    all: pose proof (end_word _ _ _ _ H) as Upper; cbn [bytes set_reg r_end] in Upper;
      rewrite ?End in Upper; rewrite Upper,empty_span; unfold object_cap; destruct (ro b);
      cbn -[object_region raw_address]; rewrite Found; cbn -[raw_address]; rewrite End;
      pose proof (empty_span (addr b) (raw_address x lo) (raw_address x hi)) as Zero;
      unfold span_bit in Zero; now rewrite Zero.
Qed.
