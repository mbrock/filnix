(** A store into a local changes the IR bytes, but it leaves the
    collector's view of the heap alone. The public call reserves
    the local's address even when a private frame performs the write. *)
From Backend Require BufferedBase BufferedSegment BufferedAdvance FixedPublic FixedSender FixedAnchor BufferedFrame BufferedCut BufferedSaved BufferedLet.
From Backend Require BufferedOrigin.
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Backend Require Import Amd64Word Amd64Memory Amd64Machine Amd64Checks Amd64NativeHeap SelectLocalFrame SelectLocalSpace
  Amd64Aux Amd64Published Located Gimso SelectHeap SelectRep SelectFootprint SelectRuntime SelectRetained SelectStoreHeap.
From Backend Require PacketRoot.
Local Open Scope Z_scope.

Lemma retain_write w md c l next v (K : tracked) ro arrays base n off width val aux boxes :
  let m := lc_mem l in let space := local_space w in
  BufferedBase.ready w md c -> local_objects (call_function c) <> nil \/ nested md ->
  fst space <= addr base -> addr base+n <= snd space ->
  object_region base (m_regions m) = Some (mkRegion base (addr base+n) Stack Live) ->
  (forall i, 0 <= i < n -> exclusive m base (addr base+i)) -> ~ K base ->
  0 <= off -> off+width <= n ->
  (forall x, ~ addr base <= x < addr base+n -> aux x = m_aux m x /\ boxes x = atomic_address m x) ->
  lc_mem next = mkMem (m_bytes (store_bytes m (addr base+off) width val)) (m_regions m) aux boxes ->
  retained_on w md c l v K ro arrays -> retained_on w md c next v K ro arrays.
Proof.
  intros m space Ready Locals Low High At Own Out Start End Same Eq [History Lock Cache Heap Data Apart Shadows Meta Outside Hidden].
  assert (Unchanged : forall b obj x, K b -> object_region b (m_regions m) = Some obj ->
    pointer_position (addr b) obj x -> aux x = m_aux m x /\ boxes x = atomic_address m x).
  { intros b obj x B Found Inside. apply Same. intro I. unfold pointer_position in Inside.
    destruct (Own (x-addr base) ltac:(lia)) as [_ Only]. apply Out. rewrite <- (Only b obj Found ltac:(lia)). exact B. }
  constructor; try assumption; rewrite Eq.
  - apply (local_stable _ _ _ (BufferedBase.locals _ _ _ Ready) Locals v _ _ History).
    eapply local_write; [exact Low|exact High|exact At|reflexivity|].
    intros x Away. split; [|exact (Same x Away)]. cbn [store_bytes m_bytes].
    destruct (_ && _) eqn:E; [rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E; lia|reflexivity].
  - intros t Map Private. destruct (Heap t Map Private) as [Header Separate Bytes Mapped Array Space Shadow Ends Plain].
    constructor; try assumption.
    + intros b obj B Found x Inside. cbn [store_bytes m_bytes]. destruct (_ && _) eqn:E; [|now apply Bytes with b obj].
      rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in E.
      destruct (Own (x-addr base) ltac:(lia)) as [_ Only]. exfalso. apply Out. rewrite <- (Only b obj Found ltac:(lia)). exact B.
    + intros b obj B Found x Inside. specialize (Shadow _ _ B Found x Inside).
      unfold shadow_on,aux_at in *. unfold pair_entry. cbn [m_aux atomic_address].
      rewrite (proj1 (Unchanged _ _ _ B Found Inside)),(proj2 (Unchanged _ _ _ B Found Inside)). destruct (arrays b =? 0); [exact Shadow|].
      destruct Shadow as (Lo & Hi & Acc & Pair & Even & Root).
      split; [exact Lo|]. split; [exact Hi|]. split; [exact Acc|]. split; [exact Pair|]. split; [exact Even|].
      eapply (lower_same _ m _ t); [reflexivity|reflexivity|intros; reflexivity|exact Root].
  - exact Data.
  - eapply protected_transport; [exact Apart|apply Heap; [reflexivity|intros; now split]|reflexivity|reflexivity|intros; reflexivity].
  - set (t := mkMem _ _ aux boxes).
    assert (Old : forall lw cap, shadow_ref K t arrays v lw cap -> shadow_ref K m arrays v lw cap).
    { intros lw cap (b & obj & x & B & Found & Pos & NZ & Read & Cap).
      exists b,obj,x. split; [exact B|]. split; [exact Found|]. split; [exact Pos|]. split; [exact NZ|]. split; [exact Read|].
      unfold aux_at. rewrite <- (proj1 (Unchanged _ _ _ B Found Pos)). exact Cap. }
    destruct Shadows as (Object & Fn & Opaque & Auth & ApartH). split.
    2: { split; [intros; apply Fn; now apply Old|]. split; [intros; apply Opaque; now apply Old|]. split; [exact Auth|].
         intros x Word Protected. apply (ApartH x Word). destruct Protected;
           [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto. }
    intros lw b flag Ref. destruct (Object lw b flag (Old _ _ Ref)) as [Singleton Rules].
    split; [exact Singleton|]. intro E. destruct (Rules E) as (Access & Away & Others).
    split; [exact Access|]. split.
    + intros x Range Word. apply (Away x Range). destruct Word;
        [constructor|apply protect_metadata|apply protect_frame|eapply protect_data|eapply protect_pending|contradiction]; eauto.
    + destruct Others as (Handles & Sep & Unique & SameRef). split; [exact Handles|]. split; [intros d cap Other; apply (Sep d cap); now apply Old|].
      split; [exact Unique|]. intros d f H. apply (SameRef d f). now apply Old.
  - destruct Outside as [Bytes Slots Sep Links Pins Rows]. constructor; try assumption.
    intros p cap Root. eapply home_change; [exact (Slots _ _ Root)|reflexivity|auto|auto|auto|intros; now split].
  - exact Hidden.
Qed.
