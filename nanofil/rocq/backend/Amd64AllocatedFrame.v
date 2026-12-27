(** The compiler plans the stack frame after fusing checks with
    memory accesses. We show that each temporary still defined
    at that point has storage if it spills. A proof temporary
    removed by fusion needs no home. *)

From Stdlib Require Import ZArith List Bool Lia.
From Nanofil Require Import Term Syntax Maps.
From Backend Require Import Order Plan Fuse Liveness FrameSlots Abi Layout Regs
  Amd64AllocatedState Amd64AllocatedSpill Amd64AllocatedPool.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## From definitions to live ranges

    The parameters and the results of phis and instructions all
    contribute names to the frame. The liveness pass computes a
    range for every temporary in this list if it succeeds. *)

Definition frame_temps ps bs :=
  map (fun p => (snd p, fst p)) ps ++
  flat_map (fun b => map phi_dest (fb_phis b) ++ flat_map finst_defs (fb_insts b)) bs.

Local Lemma all_some_in {A B} (f : A -> option B) xs ys x :
  all_some f xs = Some ys -> In x xs ->
  exists y, f x = Some y /\ In y ys.
Proof.
  revert ys. induction xs as [|a xs IH]; intros ys Done Here; [contradiction|].
  cbn [all_some] in Done.
  destruct (f a) as [b|] eqn:One; [|discriminate].
  destruct (all_some f xs) as [tail|]; [|discriminate]. injection Done as <-.
  destruct Here as [<-|Rest].
  - exists b. split; [exact One|now left].
  - destruct (IH tail eq_refl Rest) as [y [Ok InTail]].
    exists y. split; [exact Ok|now right].
Qed.

Local Lemma ranges_cover ps bs temps rs n :
  In n (map fst temps) ->
  temp_ranges ps bs temps = Some rs -> In n (map rg_name rs).
Proof.
  intros Here Done. unfold temp_ranges in Done.
  destruct (temp_liveness bs) as [live|]; [|discriminate].
  destruct (all_some _ _) as [ranges|] eqn:Ranges; [|discriminate].
  injection Done as <-. apply sort_names; [|].
  - intros r r'. unfold range_compare.
    repeat (destruct (Z.compare _ _); try discriminate). auto.
  - apply in_map_iff in Here as [x [<- Here]].
    destruct (all_some_in _ _ _ _ Ranges Here) as [r [Ok InRanges]].
    apply in_map_iff. exists r. split; [|exact InRanges].
    destruct (nm_find _ _) in Ok; [|discriminate].
    destruct (nm_find _ _) in Ok; [|discriminate].
    destruct (class_pool _) in Ok; [|discriminate].
    now injection Ok as <-.
Qed.

Local Lemma storage_key p count i :
  0 <= i < count -> In (KStorage p i) (storage_keys p count).
Proof.
  intro Index. apply in_map_iff. exists (Z.to_nat i).
  split; [now rewrite Z2Nat.id by lia|]. apply in_seq. lia.
Qed.

(** A function with a setjmp gives each temporary its own key.
    Otherwise the compiler creates an alias to the pool slot and
    reserves space for the whole pool. *)
Local Lemma storage_declared sites ps bs temps keys lowers aliases n :
  In n (map fst temps) ->
  temp_storage sites ps bs temps = Some (keys,lowers,aliases) ->
  spill_declared (mkFrame keys lowers aliases) n.
Proof.
  intros Here Done. destruct sites as [|site sites].
  - unfold temp_storage, temp_slots in Done.
    destruct (temp_ranges ps bs temps) as [rs|] eqn:Ranges; [|discriminate].
    injection Done as <- <- <-.
    destruct (allocated_pool rs n (ranges_cover _ _ _ _ _ Here Ranges))
      as [p [i [Alias Index]]].
    right. exists p,i. split.
    + apply in_flat_map. exists (n,(p,i)). split; [exact Alias|].
      destruct p; now left.
    + cbn [fr_plain]. rewrite !in_app_iff.
      destruct p; auto using storage_key.
  - cbn [temp_storage] in Done. destruct (existsb _ _); [discriminate|].
    injection Done as <- <- <-. left. apply in_map_iff in Here as [x [<- Here]].
    apply in_map_iff. exists x. auto.
Qed.

Theorem frame_declared sites ps bs ret fr payload locals n :
  In n (map fst (frame_temps ps bs)) ->
  frame_of sites ps bs ret = Some (fr,payload,locals) -> spill_declared fr n.
Proof.
  intros Here Done. unfold frame_of in Done.
  destruct (temp_storage _ _ _ _) as [[[keys lowers] aliases]|] eqn:Storage;
    [|discriminate]. injection Done as <- <- <-.
  assert (Kept : In n (map fst (sort temp_compare (frame_temps ps bs)))).
  { apply sort_names; [|exact Here].
    intros x y. unfold temp_compare. destruct (term_compare _ _); congruence. }
  destruct (storage_declared _ _ _ _ _ _ _ _ Kept Storage)
    as [Plain|[p [i [Alias Key]]]].
  - left. apply in_or_app. now left.
  - right. exists p,i. split; [exact Alias|]. apply in_or_app. now left.
Qed.

(** ## Offsets for lowered functions

    The register allocator numbers the original function, before
    fusion removes any of its definitions. We consider the live
    names whose definitions survive and use the offsets from
    the frame that the allocator builds for that function. *)

Lemma lowered_spill sy f bs p n :
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  lower_function sy f = Some p ->
  In n (map fst (frame_temps (body_params f) bs)) ->
  spill_declared (pl_frame p) n.
Proof.
  intros Fused Lower Here. unfold lower_function in Lower.
  rewrite Fused in Lower.
  destruct (signature _ _) in Lower; [|discriminate].
  destruct (return_protocol _) in Lower; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame in Lower;
    [|discriminate].
  destruct (all_some _ _) in Lower; [|discriminate].
  destruct (public_object _) in Lower; [|discriminate].
  injection Lower as <-. exact (frame_declared _ _ _ _ _ _ _ _ Here Frame).
Qed.

(** Sharing the lower bound of a parameter can change the alias
    of a root. It leaves every payload slot and alias intact. *)
Lemma shared_spill params p n :
  spill_declared (pl_frame p) n ->
  spill_declared (pl_frame (share_param_lowers params p)) n.
Proof.
  unfold share_param_lowers. destruct (fold_left _ _ _); [auto|].
  intros [Direct|[pool [i [Alias Plain]]]].
  - now left.
  - right. exists pool,i. split; [|exact Plain].
    apply in_map_iff. exists (KTmp n, KStorage pool i). auto.
Qed.

Theorem lowered_homes sy f bs p params rm live :
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  lower_function sy f = Some p ->
  let '(tm,cm,rev_names,count) := number_func_blocks (fn_blocks f)
    (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
  let names := rev' rev_names in
  let rc := build_rctx (share_param_lowers params p) names cm rm in
  (forall i, In i live -> (i < count)%nat) ->
  (forall i n, In i live -> nm_find n tm = Some i ->
     zmap_find_nat i rm = None ->
     In n (map fst (frame_temps (body_params f) bs))) ->
  numbered_homes rc names rm (computed_slot_of rc names) live.
Proof.
  intros Fused Lower. pose proof (computed_homes f (share_param_lowers params p) rm live) as Homes.
  destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
  intros names rc Range Kept. apply Homes; [exact Range|].
  intros i n Live Number Spill. apply shared_spill.
  exact (lowered_spill sy f bs p n Fused Lower (Kept i n Live Number Spill)).
Qed.
