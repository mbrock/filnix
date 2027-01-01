(** A buffered caller receives a buffer instead of stack arguments.
    Its entry still maps every word the collector reads while tracing
    a [[root]] through a suspended call. *)
From Backend Require BufferedAccess.
From Backend Require SelectAuxKeep BufferedBase BufferedScan FixedSender.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Flow
  Amd64File Amd64NativeHeap Amd64Survives Amd64AuditWorld Amd64StaticUsesLines Located SelectHeap Gimso SelectRep SelectRuntime
  SelectStack SelectRetained SelectMap SelectMapStack SelectMapOrigin SelectMapOuter SelectMapBounds
  SelectMapChain SelectContext SelectFootprint Amd64Checks.
From Backend Require Import SelectCrossMap Amd64Step Amd64Layout Amd64Lowering.
Local Open Scope Z_scope.
Theorem cross_scan w md c v K m : let base := call_machine c in
  validated md -> BufferedAccess.ready w md c -> FixedSender.backed c v -> surviving base v -> metadata_kept w base v ->
  limit base - stack_slack <= stack v <= stack base -> tls v = tls base ->
  rows w md base v (top v) -> mapped_slots w base K m v ->
  all_slots w K m v (tls v) (stack v+8) (top v) (saved_origin v) /\
  aux_rows w K m v (tls v) (stack v+8) (top v) (saved_origin v) /\
  (forall x, outer_word v x -> reserved base x \/ outer_word base x).
Proof.
  intros base Valid Ready Back Links Meta Range TLS Rows Slots.
  destruct Slots as (Pages & Words & Arrays & Protected).
  destruct (BufferedAccess.callers _ _ _ Ready) as [K0 Roots].
  destruct (BufferedAccess.limits _ _ _ Ready) as (_ & Sep & _).
  change (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) in Sep.
  assert (Shape : forall h, rows w md base v h -> covered_shape w base v (stack v+8) h (word_at v (h+8))).
  { intros h R. induction R as [|f pl rc s p Fn Plan Ctx NZ Origin Low High Tail IH].
    - destruct (outer_shape _ _ _ (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))) Links Pages Meta) as [Map Cover].
      split; [eapply lower_floor; [|exact Map]; unfold base in *; lia|exact Cover].
    - apply add_row; [exact NZ| |exact IH].
      eapply BufferedScan.linked_row_access; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Ready|exact Back|exact Origin|unfold base in *; lia|exact High|].
      unfold base,thread_reserve in *. lia. }
  destruct (Shape _ Rows) as [[End Frames] Cover].
  assert (Path : forall p o, linked_frame v (saved_origin v) p o -> frame_chain v (top v) (word_at v (top v+8)) p o).
  { intros p o Link. assert (NZ : top v <> 0) by (induction Link; assumption).
    unfold saved_origin in Link. now rewrite (proj2 (Z.eqb_neq _ _) NZ) in Link. }
  unfold top_link in Arrays,Protected. rewrite <- TLS in Arrays,Protected. split.
  - rewrite TLS. split; [split; [exact End|intros p o L; now apply Frames,Path]|].
    unfold top_link in Words. rewrite <- TLS in Words. intros p o L. exact (Words _ _ (Path _ _ L)).
  - split.
    + intros p o L. destruct (Arrays _ _ (Path _ _ L)) as [Count Cells]. split; [exact Count|].
      intros i I. destruct (Cells _ I) as [Good Rest]. split; [|exact Rest].
      eapply SelectAuxKeep.lower_floor; [|exact Good]. lia.
    + intros x (p & o & L & _ & [At|(q & (i & I & _ & Q) & X)]).
      * exact (Cover _ _ (Path _ _ L) x At).
      * exact (Protected _ _ (Path _ _ L) i I q Q x X).
Qed.
