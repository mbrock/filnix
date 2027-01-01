(** The private stack ends at the adapter. The collector continues
    from there along the links that the public caller supplied. *)
From Backend Require BufferedAccess BufferedBase BufferedScan SelectSuspended.
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Machine Amd64Word Amd64Memory Amd64Flow
  Amd64File Amd64NativeHeap Amd64Survives Amd64AuditWorld Amd64StaticUsesLines Located SelectHeap Gimso SelectRep SelectRuntime
  SelectStack SelectRetained SelectMap SelectMapStack SelectMapOrigin SelectMapOuter SelectMapBounds
  SelectMapChain SelectContext SelectFootprint Amd64Checks.
Local Open Scope Z_scope.
From Backend Require Import SelectCrossMap. From Backend Require RootSaved ProviderRoot BufferedScan.
Lemma suspended_rows_access w md rt c root cs entry v ls : let base := call_machine c in
  BufferedAccess.setup w md c root -> origin_links w rt -> metadata_kept w base v ->
  chain md (call_machine root) cs entry v ls -> Forall2 (SelectSuspended.caller md rt v) cs ls ->
  stack v <= stack entry -> rows w md base v (top entry).
Proof.
  intros base Ready Origins Meta Chain. pose proof (BufferedAccess.private_root _ _ _ _ Ready) as Pair. pose proof (proj1 Pair) as Low0. fold base in Low0. destruct Pair as (_ & _ & Thread & _ & Head0 & _). fold base in Head0,Thread.
  assert (Same : top (call_machine root) = top base).
  { change (top_link (call_machine root) (call_machine root) = top_link base base). unfold top_link. rewrite Thread. exact Head0. }
  induction Chain as [v|lf pd cs parent before u addr v links pl rc sy f
    Chain IH Plan Ctx Body Range Order TLS Limit Top Regs Keep Args Bounds Link].
  - intros. rewrite Same. constructor.
  - intros All Low. rewrite pushed_stack in Low by lia.
    remember (if rc_framed rc then frame_link rc parent :: links else links) as nodes eqn:Eq.
    destruct nodes as [|p tail]; inversion All as [|? ? ? ? Head Rest]; subst.
    destruct Head as (Fn & _ & Framed & which & Kind & Origin).
    pose proof (Framed _ _ Plan Ctx) as Frame. rewrite Frame in Eq. injection Eq as Node Tail. subst p tail.
    destruct (Link Frame) as [NZ Away]. pose proof (body_frame _ _ _ _ _ Body) as Saved.
    change (rows w md base v (top_link (push_address u addr) (push_address u addr))).
    unfold top_link at 1. rewrite pushed_tls,TLS. rewrite (frame_top _ _ _ Saved),Frame in Top.
    unfold top_link in Top. rewrite Top.
    eapply local; [exact Fn|exact Plan|exact Ctx|exact NZ| | |pose proof (proj1 (chain_bounds _ _ _ _ _ _ Chain));lia|].
    + eapply BufferedScan.loaded_origin_access; [exact (BufferedAccess.public _ _ _ _ Ready)|..];eassumption.
    + rewrite <- (proj1 (proj2 Saved)). lia.
    + assert (Private : private_word rc parent (frame_link rc parent)).
      { right. left. exists (top_link parent parent). split; [|exact Away].
        right. right. right. right. right. rewrite Frame. left. split; reflexivity. }
      unfold word_at. rewrite (read_at_agree S64 _ _ _ (Keep _ Private)),(frame_parent _ _ _ Saved Frame).
      apply IH; try assumption; lia.
Qed.

Definition suspended_rows w md rt c root cs entry v ls setup :=
  suspended_rows_access w md rt c root cs entry v ls (BufferedAccess.prepared _ _ _ _ setup).
