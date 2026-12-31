(** The caller already supplies a readable stack map. We only have to
    prove that the new rows lie in the caller's loan and that earlier
    rows still belong to its callers. This argument works for a caller
    whose [[snapshot]] replaced its incoming stack parameters.
    No top-level theorem uses this stack map proof yet. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Flow
  Amd64File Amd64NativeHeap Amd64Survives Amd64AuditWorld Amd64StaticUsesLines Located SelectHeap Gimso SelectRep SelectRuntime
  SelectStack SelectRetained SelectMap SelectMapStack SelectMapOrigin SelectMapOuter SelectMapBounds
  SelectMapChain SelectContext SelectFootprint Amd64Checks SelectCrossMap SelectFramedSafety SelectIndirectLink.
From Backend Require SelectAuxKeep SelectRoots BufferedOrigin ColdOrigin PacketRoot.
Local Open Scope Z_scope.

(** Both bindings retain the caller's stack map and metadata. *)
Lemma preserve w md o how : BufferedOrigin.source w md o how -> preservation w md o.
Proof.
  destruct how; [|intros (_ & _ & _ & _ & P & _); exact P].
  cbn [BufferedOrigin.source]. destruct (BufferedOrigin.fixed_buffer o); [|apply ColdOrigin.source_preservation].
  intros (_ & site & xs & (_ & _ & _ & _ & P & _) & _). exact P.
Qed.

(** Each row describes either a private frame or an older caller.
    The plan bounds the slots in each private frame. *)
Lemma coverage w md base v : validated md ->
  scan_shape w base (tls base) (stack base+8) (top base) (saved_origin base) ->
  surviving base v -> outer_mapped base v -> metadata_kept w base v ->
  limit base - stack_slack <= stack v ->
  forall h, rows w md base v h -> forall p o, frame_chain v h (word_at v (h+8)) p o -> covered_row base v p o.
Proof.
  intros Valid Shape Links Pages Meta Floor h R. induction R as [|f pl rc s p Fn Plan Ctx NZ Origin Low High Tail IH].
  - exact (proj2 (outer_shape _ _ _ Shape Links Pages Meta)).
  - intros q o Path. apply split_chain in Path; [|exact NZ]. destruct Path as [[-> ->]|Path]; [|exact (IH _ _ Path)].
    destruct (row_bounds _ _ _ _ Valid Fn Plan Ctx) as [[Size Depth] _].
    destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & _ & Len & _). rewrite Zlength_correct in Len.
    intros x At. left. left. destruct Origin as (_ & _ & _ & _ & Total & Sites & Locals).
    destruct At as [Header|(i & I & At)]; unfold p,frame_link,at_slot in *; [lia|].
    unfold ordinary in I. rewrite Total,Sites,Locals in I.
    change (0 <= i < SelectRoots.count (entry_plan f pl)) in I. lia.
Qed.

(** The new stack map covers the roots and auxiliary arrays that the
    provider inherits from the sender. *)
Lemma scan w md o how F c args : let base := call_machine o in let v := call_machine c in
  BufferedOrigin.provenance w md o how F c -> entered_generic F w c args -> valid_context w F c ->
  all_slots w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v) /\
  aux_rows w (kept F) (call_memory c) v (tls v) (stack v+8) (top v) (saved_origin v) /\
  (forall x, outer_word v x -> reserved (outer F) x \/ outer_word (outer F) x).
Proof.
  intros base v (Valid & Src & Base & _ & Nested & Links & Rows & Pages)
    (_ & Low & _ & _ & Limit & TLS & _ & State & _) (_ & _ & _ & Shape & Words & Arrays & Protected).
  destruct (entry_frames _ _ _ (preserve _ _ _ _ Src)) as [K Old].
  pose proof (metadata_intact _ _ _ _ _ _ _ State) as Meta.
  rewrite Base in Meta,TLS,Limit,Shape,Words,Arrays,Protected |- *.
  fold base v in Meta,TLS,Limit,Shape,Words,Arrays,Protected,Low,Nested |- *.
  pose proof (coverage _ _ base v Valid (proj1 (proj1 (proj1 (import_map _ _ _ _) Old))) Links Pages Meta ltac:(lia) _ Rows) as Cover.
  assert (Path : forall p o, linked_frame v (saved_origin v) p o -> frame_chain v (top v) (word_at v (top v+8)) p o).
  { intros p a Link. assert (NZ : top v <> 0) by (induction Link; assumption).
    unfold saved_origin in Link. now rewrite (proj2 (Z.eqb_neq _ _) NZ) in Link. }
  unfold top_link in Shape,Words,Arrays,Protected. rewrite <- TLS in Shape,Words,Arrays,Protected.
  split.
  - split; [split; [exact (proj1 Shape)|intros p a L; exact (proj2 Shape _ _ (Path _ _ L))]|].
    intros p a L. exact (Words _ _ (Path _ _ L)).
  - split.
    + intros p a L. destruct (Arrays _ _ (Path _ _ L)) as [Count Cells]. split; [exact Count|].
      intros i I. destruct (Cells _ I) as [Good Rest]. split; [|exact Rest].
      eapply SelectAuxKeep.lower_floor; [|exact Good]. lia.
    + intros x (p & a & L & _ & [At|(q & (i & I & _ & Q) & X)]).
      * exact (Cover _ _ (Path _ _ L) x At).
      * exact (Protected _ _ (Path _ _ L) i I q Q x X).
Qed.
