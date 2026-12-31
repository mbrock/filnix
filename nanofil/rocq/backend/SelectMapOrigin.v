(** The collector must scan the same slots before and after a [[poll]].
    The poll can change which [[origin]] describes the frame. We show
    that both records give the collector the same counts. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics.
From Backend Require Import Plan Layout Regs Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Step Amd64Survives Amd64StaticUsesLines SelectTerms SelectRep SelectRuntime SelectMap SelectMapKeep.
From Backend Require SelectRoots SelectRetained.
Import ListNotations.
Local Open Scope Z_scope.

Definition loaded w v o p :=
  let info := word_at v o in
  o <> 0 /\ accessible S64 o v = true /\ listed w o info /\
  (forall d, d = 16 \/ d = 36 \/ d = 40 -> accessible S32 (info+d) v = true) /\
  origin_counts v info p.

(** A private body reads the same [[origin]] records as its public
    adapter. The metadata at entry suffices for either calling convention. *)
Lemma loaded_origin_by w md rt c v f pl which o :
  SelectRetained.preservation w md c -> origin_links w rt -> metadata_kept w (call_machine c) v ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  In which ["n"%string;"c"%string] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some o ->
  loaded w v o (entry_plan f pl).
Proof.
  intros Ready Honest Meta Fn Plan Kind Symbol.
  destruct (SelectRetained.entry_origins _ _ _ Ready) as (Origins & Records & Pages).
  destruct (Origins _ Fn which ltac:(simpl in Kind |- *; tauto)) as (addr & info & Entry & Counts).
  destruct (Honest _ _ _ _ Entry) as [Addr _]. rewrite Symbol in Addr. injection Addr as <-.
  assert (Listed : listed w o info) by (eexists; exact Entry).
  destruct (Records _ _ Listed) as [NZ Value]. specialize (Counts _ Plan).
  rewrite <- Value in Listed,Counts. destruct (counts_kept _ _ _ _ Meta Listed) as (Eq & _ & Keep).
  assert (Read : forall x, metadata w x -> mapped v x = true).
  { intros x At. rewrite (proj2 (Meta _ At)). exact (proj1 (Pages _ At)). }
  unfold loaded. rewrite Eq. split; [exact NZ|]. split.
  - apply all_mapped_spec. intros i I. apply Read. right. left. do 2 eexists. split; [exact Listed|left; cbn in I; lia].
  - split; [exact Listed|]. split.
    + intros d D. apply all_mapped_spec. intros i I. apply Read. right. left. do 2 eexists.
      split; [exact Listed|right; cbn in I; lia].
    + unfold origin_counts. rewrite (proj1 (Keep 16 ltac:(auto))),(proj1 (Keep 36 ltac:(auto))),(proj1 (Keep 40 ltac:(auto))).
      unfold entry_plan,share_param_lowers in *. destruct (setjmp_func f),(shared_flights f); exact Counts.
Qed.

Lemma loaded_origin w md rt c v f pl which o :
  ready w md c -> origin_links w rt -> metadata_kept w (call_machine c) v ->
  In (IFunc f) md -> Abi.lower_function (Abi.module_symbols md) f = Some pl ->
  In which ["n"%string;"c"%string] -> symbol_address rt (origin_label (name_text (fn_name f)) which) = Some o ->
  loaded w v o (entry_plan f pl).
Proof. intro R. exact (loaded_origin_by w md rt c v f pl which o (SelectRetained.fixed_preservation _ _ _ R)). Qed.

Theorem switch_origin w K m v thread floor h old new p :
  loaded w v old p -> loaded w v new p -> all_slots w K m v thread floor h old ->
  all_slots w K m v thread floor h new.
Proof.
  intros (_ & _ & _ & _ & X & Y & Z) (NZ & O & List & Read & A & B & C) Map.
  eapply reorigin; [exact Map|exact NZ|exact O|exact List|].
  intros d D. split; [exact (Read d D)|]. destruct D as [-> | [-> | ->]]; congruence.
Qed.

(** The collector skips the suffixes for jump buffers and local
    arrays. The compiler puts those suffixes after the ordinary
    slots, so subtracting their lengths cannot give a negative count. *)
Lemma loaded_frame w v thread floor h o sy f pl :
  let p := entry_plan f pl in
  Abi.lower_function sy f = Some pl -> loaded w v o p ->
  floor <= h -> accessible S64 h v = true -> accessible S64 (h+8) v = true ->
  frame_apart_at thread v h (word_at v o) ->
  (forall i, 0 <= i < SelectRoots.count p ->
    accessible S64 (h+16+8*i) v = true) ->
  frame_map w v thread floor h o.
Proof.
  intros p Plan (NZ & O & List & Read & Total & Sites & Locals) Lo P Q Apart Words.
  destruct (SelectRoots.root_prefix _ _ _ Plan) as (pre & post & _ & Len & _).
  refine (conj Lo (conj P (conj Q (conj Apart (conj NZ (conj O (conj List (conj (Read 16 _) (conj (Read 36 _) (conj (Read 40 _) _)))))))))); try tauto.
  split.
  - rewrite Total,Sites,Locals. fold p in Len. unfold SelectRoots.count in Len. rewrite Zlength_correct in Len. lia.
  - intros i I. apply Words. unfold ordinary in I. now rewrite Total,Sites,Locals in I.
Qed.
