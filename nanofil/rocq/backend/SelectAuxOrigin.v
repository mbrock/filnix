(** A [[poll]] uses the origin passed in RSI. The caller may have
    saved a different origin for the same function. Both identify
    the same arrays and the same words in those arrays. *)
From Stdlib Require Import List ZArith Lia.
From Nanofil Require Import Values Memory.
From Backend Require Import SelectFootprint Amd64Machine Amd64Word Amd64Memory Amd64Step Amd64NativeHeap
  SelectTerms SelectRep SelectRuntime SelectMap SelectMapOrigin SelectAuxKeep.
Local Open Scope Z_scope.

Theorem switch_aux w s K m v h old new p :
  loaded w v old p -> loaded w v new p -> mapped_aux w s K m v h old ->
  mapped_aux w s K m v h new.
Proof.
  intros Old New [Rows Cover]. split; intros a o Link;
    destruct (other_origin _ _ old _ _ _ Link) as [(-> & -> & NZ)|Earlier];
    [specialize (Rows _ _ (current _ _ _ NZ))|now apply Rows|
     specialize (Cover _ _ (current _ _ _ NZ))|now apply Cover];
    destruct Old as (_ & _ & _ & _ & X & Y & Z); destruct New as (_ & _ & _ & _ & A & B & C);
    unfold aux_index,valid_aux in Rows,Cover |- *; cbn zeta in Rows,Cover |- *;
    now rewrite A,B,C,<- X,<- Y,<- Z.
Qed.

(** An array entry can keep an object alive even after its last use
    in the IR. The collector reads the value, not the address of the
    array or its count. *)
Theorem scan_aux w K m u v thread floor low h origin :
  0 <= floor -> top v = h -> bytes v = bytes u -> mapped v = mapped u ->
  scan_shape w u thread low h origin -> aux_rows w K m u thread floor h origin ->
  aux_rows w (scanned w K v origin m) m u thread floor h origin.
Proof.
  intros Floor Top B M [_ Map] Rows p o Link.
  destruct (Rows _ _ Link) as [Sentinel Entries]. split; [exact Sentinel|].
  intros i I. destruct (Entries i I) as (Valid & Away & Items). split; [exact Valid|]. split; [exact Away|].
  cbn zeta. intros Nonempty j Range.
  destruct (Z.eq_dec (word_at u (word_at u (p+16+8*i)+8+8*j)) 0) as [Zero|Nonzero]; [now left|].
  enough (Target : aux_target w v origin (word_at u (word_at u (p+16+8*i)+8+8*j))).
  { destruct (Items Nonempty j Range) as [Zero|[(id & obj & Eq & Keep & Obj)|[Fn|[Marker|[Outside|(k & id & Keep & Eq)]]]]].
    - now left.
    - right. left. exists id,obj. split; [exact Eq|]. split; [split; [exact Keep|]|exact Obj].
      apply SelectRuntime.auxiliary. now rewrite Eq.
    - right. right. now left.
    - right. right. right. now left.
    - right. right. right. right. now left.
    - right. right. right. right. right. exists k,id. split; [split; [exact Keep|]|exact Eq]. right. left. now rewrite Eq. }
  destruct (Map _ _ Link) as (_ & _ & _ & _ & NZ & _ & List & _).
  exists p,o. split.
  - unfold linked_frame. rewrite Top. clear Entries Items Sentinel Valid Away Nonempty Range Nonzero NZ List I.
    induction Link as [N|q r Path IH N]; [now constructor|].
    pose proof (parent _ _ _ _ _ IH ltac:(unfold word_at; rewrite B; exact N)) as Next.
    unfold word_at in Next. now rewrite B in Next.
  - split; [exact NZ|]. split; [unfold word_at; now rewrite B|]. exists i.
    apply (SelectAuxKeep.lower_floor _ _ _ _ _ _ Floor) in Valid.
    unfold aux_index,valid_aux,aux_readable,accessible,word_at in *. rewrite B,M.
    exact (conj I (conj Valid (conj Nonempty (ex_intro _ j (conj Range (conj eq_refl Nonzero)))))).
Qed.
