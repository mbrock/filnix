(** A variadic caller receives a buffer instead of stack arguments.
    Its entry still maps every word the collector reads while tracing
    a [[root]] through a suspended call. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Flow
  Amd64File Amd64NativeHeap Amd64Survives Amd64AuditWorld Amd64StaticUsesLines Located SelectHeap Gimso SelectRep SelectRuntime
  SelectStack SelectRetained SelectMap SelectMapStack SelectMapOrigin SelectMapOuter SelectMapBounds
  SelectMapChain SelectContext SelectFootprint Amd64Checks.
From Backend Require Import SelectCrossMap Amd64Step Amd64Layout Amd64Lowering.
From Backend Require SelectAuxKeep SelectRoots PacketRoot ImageOrigin.
Local Open Scope Z_scope.
Lemma stack_word w md c v p : PacketRoot.Generic.ready w md c -> PacketRoot.backed c v ->
  limit (call_machine c) - stack_slack <= p -> p <= stack (call_machine c) -> accessible S64 p v = true.
Proof.
  intros Ready Map Low High. apply all_mapped_spec. intros i I. change (0 <= i < 8) in I.
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & Adapter & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl & rc & K & ro & _ & _ & _ & _ & (_ & _ & Pages) & _).
  rewrite Map.
  - apply Pages. left. change (limit (call_machine c) - stack_slack <= p+i < stack (call_machine c)+8). lia.
  - unfold PacketRoot.lent,PacketRoot.stack_end. rewrite Adapter,Z.mul_0_r,Z.add_0_r. left. lia.
Qed.
Theorem linked_row w md c v f pl rc s floor o :
  let base := call_machine c in let sy := Abi.module_symbols md in
  Validate.valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  PacketRoot.Generic.ready w md c -> PacketRoot.backed c v -> loaded w v o (entry_plan f pl) ->
  limit base - stack_slack <= floor <= at_slot s (depth rc) -> stack s <= stack base ->
  (stack base+8 <= tls base \/ tls base+thread_reserve <= floor) ->
  frame_map w v (tls base) floor (frame_link rc s) o /\ covered_row base v (frame_link rc s) o.
Proof.
  intros base sy Valid Fn Plan Ctx Ready Map Origin Range High Apart.
  destruct (row_bounds _ _ _ _ Valid Fn Plan Ctx) as [[Size Depth] _].
  destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & _ & Len & _). rewrite Zlength_correct in Len.
  split.
  2: { intros x At. left. left. destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
       destruct At as [Header|(i & I & At)]; unfold frame_link,at_slot in *; [lia|].
       unfold ordinary in I. rewrite Total,Sites,Locals in I.
       change (0 <= i < SelectRoots.count (entry_plan f pl)) in I. lia. }
  pose proof (stack_word _ _ _ _ (frame_link rc s) Ready Map) as P.
  pose proof (stack_word _ _ _ _ (frame_link rc s+8) Ready Map) as Q.
  eapply loaded_frame; [exact Plan|exact Origin| |apply P|apply Q| |].
  all: unfold frame_link,at_slot,thread_reserve in *; fold base; try lia.
  - pose proof (proj2 (PacketRoot.Generic.initial_cc _ _ _ Ready)) as Buffer.
    destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
    split.
    + split; [lia|]. intros x X InBuffer. apply (proj2 (Buffer x InBuffer)). fold base. lia.
    + intros i I. unfold ordinary in I. rewrite Total,Sites,Locals in I.
      change (0 <= i < SelectRoots.count (entry_plan f pl)) in I.
      split; [lia|]. intros x X InBuffer. apply (proj2 (Buffer x InBuffer)). fold base. lia.
  - intros i I. apply (stack_word _ _ _ _ _ Ready Map); fold base; lia.
Qed.
Theorem cross_scan w md c v K m : let base := call_machine c in
  validated md -> ImageOrigin.source w md c -> ImageOrigin.backed c v -> surviving base v -> metadata_kept w base v ->
  limit base - stack_slack <= stack v <= stack base -> tls v = tls base ->
  rows w md base v (top v) -> mapped_slots w base K m v ->
  all_slots w K m v (tls v) (stack v+8) (top v) (saved_origin v) /\
  aux_rows w K m v (tls v) (stack v+8) (top v) (saved_origin v) /\
  (forall x, outer_word v x -> reserved base x \/ outer_word base x).
Proof.
  intros base Valid Ready Back Links Meta Range TLS Rows Slots.
  unfold ImageOrigin.source in Ready. unfold ImageOrigin.backed,ImageOrigin.lent in Back.
  destruct (PacketRoot.adapter c); [|exact (SelectCrossMap.cross_scan _ _ _ _ _ _ Valid Ready Back Links Meta Range TLS Rows Slots)].
  destruct Slots as (Pages & Words & Arrays & Protected).
  destruct (PacketRoot.Generic.initial_call _ _ _ Ready) as
    (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & args & pl0 & rc0 & K0 & ro & _ & _ & _ & _ & (_ & Sep & _) & _ & _ & Roots & _).
  change (tls base + 24 <= limit base - stack_slack \/ stack base + 8 <= tls base) in Sep.
  assert (Shape : forall h, rows w md base v h -> covered_shape w base v (stack v+8) h (word_at v (h+8))).
  { intros h R. induction R as [|f pl rc s p Fn Plan Ctx NZ Origin Low High Tail IH].
    - destruct (outer_shape _ _ _ (proj1 (proj1 (proj1 (import_map _ _ _ _) Roots))) Links Pages Meta) as [Map Cover].
      split; [eapply lower_floor; [|exact Map]; unfold base in *; lia|exact Cover].
    - apply add_row; [exact NZ| |exact IH].
      eapply linked_row; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Ready|exact Back|exact Origin|unfold base in *; lia|exact High|].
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
