(** The caller can retain garbage until its next [[poll]]. At a file
    boundary we keep only the objects the collector can trace. Each
    pointer argument still needs a source in the caller's stack map. *)

From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Flow
  Amd64File Amd64NativeHeap Amd64Survives Amd64AuditWorld Amd64StaticUsesLines Located SelectHeap Gimso SelectRep SelectRuntime
  SelectStack SelectRetained SelectMap SelectMapStack SelectMapOrigin SelectMapOuter SelectMapBounds
  SelectMapChain SelectContext SelectFootprint Amd64Checks.
From Backend Require SelectInv SelectSuspended SelectAuxKeep SelectAuxOrigin.
Local Open Scope Z_scope.

(** Each new link names the compiled frame that contains it. The
    first link outside the file belongs to the previous caller. *)
Inductive rows w md base v : Z -> Prop :=
| older : rows w md base v (top base)
| local f pl rc s : let p := frame_link rc s in
    In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
    allocated_context (Abi.module_symbols md) f pl = Some rc ->
    p <> 0 -> loaded w v (word_at v (p+8)) (entry_plan f pl) ->
    stack v+8 <= at_slot s (depth rc) -> stack s <= stack base ->
    rows w md base v (word_at v p) -> rows w md base v p.

Lemma suspended_rows w md rt c cs entry v ls : let base := call_machine c in
  ready w md c -> origin_links w rt -> metadata_kept w base v ->
  chain md base cs entry v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  stack v <= stack entry -> rows w md base v (top entry).
Proof.
  intros base Ready Origins Meta Chain.
  induction Chain as [v|lf pd cs parent before u addr v links pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link].
  - intros. constructor.
  - intros All Low. rewrite pushed_stack in Low by lia.
    remember (if rc_framed rc then frame_link rc parent :: links else links) as nodes eqn:Eq.
    destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
    destruct Head as (Fn & _ & Framed & which & Kind & Origin).
    pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as Node Tail. subst p tail.
    destruct (Link Frame) as [NZ Away]. pose proof (body_frame _ _ _ _ _ Body) as Saved.
    change (rows w md base v (top_link (push_address u addr) (push_address u addr))).
    unfold top_link at 1. rewrite pushed_tls,TLS. rewrite (frame_top _ _ _ Saved),Frame in Top.
    unfold top_link in Top. rewrite Top.
    eapply local; [exact Fn|exact Plan|exact Ctx|exact NZ| | |exact (proj1 (chain_bounds _ _ _ _ _ _ Chain))|].
    + eapply loaded_origin; eassumption.
    + rewrite <- (proj1 (proj2 Saved)). lia.
    + assert (Private : private_word rc parent (frame_link rc parent)).
      { right. left. exists (top_link parent parent). split; [|exact Away].
        right. right. right. right. rewrite Frame. left. split; reflexivity. }
      unfold word_at. rewrite (read_at_agree S64 _ _ _ (Keep _ Private)),(frame_parent _ _ _ Saved Frame).
      apply IH; try assumption; lia.
Qed.

Theorem cross_scan w md c v K m : let base := call_machine c in
  validated md -> ready w md c -> backed c v -> surviving base v -> metadata_kept w base v ->
  limit base - stack_slack <= stack v <= stack base -> tls v = tls base ->
  rows w md base v (top v) -> mapped_slots w base K m v ->
  all_slots w K m v (tls v) (stack v+8) (top v) (saved_origin v) /\
  aux_rows w K m v (tls v) (stack v+8) (top v) (saved_origin v) /\
  (forall x, outer_word v x -> reserved base x \/ outer_word base x).
Proof.
  intros base Valid Ready Back Links Meta Range TLS Rows (Pages & Words & Arrays & Protected).
  assert (Shape : forall h, rows w md base v h -> covered_shape w base v (stack v+8) h (word_at v (h+8))).
  { intros h R. induction R as [|f pl rc s p Fn Plan Ctx NZ Origin Low High Tail IH].
    - destruct (outer_shape _ _ _ (initial_shape _ _ _ Ready) Links Pages Meta) as [Map Cover].
      split; [eapply lower_floor; [|exact Map]; unfold base in *; lia|exact Cover].
    - apply add_row; [exact NZ| |exact IH].
      eapply linked_row; [exact Valid|exact Fn|exact Plan|exact Ctx|exact Ready|exact Back|exact Origin|unfold base in *; lia|exact High|].
      pose proof (SelectInv.limit_apart w md c base base nil nil Ready (chain_nil _ _ _)).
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

Definition live w (K : tracked) v m := plain (fun b => K b /\ traced w K v (saved_origin v) m b).

(** The caller may never use a pointer again after it passes the
    pointer to another function. The collector still needs a way to
    find the object while the callee takes its first step. *)
Definition argument_sources w F c := let v := call_machine c in let m := call_memory c in
  let u := Amd64AuditWorld.World v m (readonly F) (fun _ => CNone) in
  forall n p b, lookup n (bindings (call_function c) (call_arguments c)) = Some (WPtr p) ->
    forall addr low, lookup n (args_of (call_function c)) = Some (Pointer addr low) ->
    incoming u low = Some (Values.addr b) -> ptr_cap p = object_cap b (readonly F b) -> kept F b ->
    traced w (kept F) v (saved_origin v) m b.

(** The collector must be able to walk back through the caller's
    stack. The caller shows which frames it added and how to reach
    the older ones. Each call also moves the stack pointer down. *)
Definition provenance w md o F inner := let base := call_machine o in let v := call_machine inner in
  validated md /\ ready w md o /\ outer F = base /\ loan F = lent o /\ stack v < stack base /\
  surviving base v /\ rows w md base v (top v) /\ outer_mapped base v /\ argument_sources w F inner.

Lemma scan_roots w K v m : all_slots w K m v (tls v) (stack v+8) (top v) (saved_origin v) ->
  aux_rows w K m v (tls v) (stack v+8) (top v) (saved_origin v) ->
  caller_roots w (live w K v m) v m.
Proof.
  intros Scan Arrays. apply import_map. split; [now apply scan_small|]. split.
  2: { eapply SelectAuxOrigin.scan_aux; [|reflexivity|reflexivity|reflexivity|exact (proj1 Scan)|exact Arrays].
       pose proof (get_reg_range S64 RSP v). unfold stack. lia. }
  intros b obj [_ Trace] _. clear obj. induction Trace as [b Slot|b Cell|n g flag Entry Hit|b r a d target Trace IH Keep F Pos Cap Found Life].
  - now apply SelectRuntime.direct.
  - now apply SelectRuntime.auxiliary.
  - eapply SelectRuntime.registered; eassumption.
  - eapply through_shadow; [exact IH|split; eassumption|exact F|exact Pos|exact Cap|exact Found|exact Life].
Qed.

Lemma scan_typed w K v m ro D : heap_on K m ro (arrays_of v) v ->
  scan_shape w v (tls v) (stack v+8) (top v) (saved_origin v) ->
  aux_rows w K m v (tls v) (stack v+8) (top v) (saved_origin v) ->
  numbered_roots D w v -> typed D w K m ro v -> typed D w (live w K v m) m ro v.
Proof.
  intros Heap [_ Map] Aux Numbers Words p cap Root.
  destruct (Words _ _ Root) as [[[Native [Null|Keep]]|Redirect]|Fn]; [left; left; auto| |left; now right|now right].
  left. left. split; [exact Native|].
  destruct (cap_eqb cap CNone) eqn:Null.
  { left. destruct cap; discriminate || reflexivity. }
  destruct Keep as (id & E & Keep). right. exists id. split; [exact E|]. split; [exact Keep|].
  assert (A : addr id = word_at v p /\ exists r, object_region id (m_regions m) = Some r).
  { revert E. inversion Native as [|b obj Found]; intro E; [destruct (ro id); discriminate|].
    assert (b = id) by (unfold object_cap in E; destruct (ro id),(ro b); congruence). subst b. split; [reflexivity|now exists obj]. }
  destruct A as [A [obj Found]]. assert (NZ : word_at v p <> 0) by (pose proof (lower_range _ _ _ _ (headers_on _ _ _ _ _ Heap _ _ Keep Found)); lia).
  destruct (Numbers _ _ Root) as (_ & Access & Find). destruct (Find NZ) as
    [(a & o & i & Link & List & I & Eq)|(a & o & i & j & Link & List & I & Nonzero & J & Eq)].
  2: { apply SelectRuntime.auxiliary. rewrite A. exists a,o. split; [exact Link|].
       split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (Map _ _ Link))))))|].
       split; [exact List|]. exists i. split; [exact I|]. split.
       - destruct (proj1 (proj2 (Aux _ _ Link) i I)) as [Read [Zero|[_ [Size Rest]]]]; [contradiction|].
         split; [exact Read|]. right. split; [left; exact (proj1 Size)|auto].
       - split; [exact Nonzero|]. exists j. rewrite <- Eq. auto. }
  apply SelectRuntime.direct. rewrite A. exists a,o. split; [exact Link|]. split; [exact (proj1 (proj2 (proj2 (proj2 (proj2 (Map _ _ Link))))))|].
  split; [exact List|]. exists i. rewrite <- Eq. auto.
Qed.
