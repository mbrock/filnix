(** The frame reserves space for each named local object. A
    negative size could move the next slot back into space that
    was already in use. We trace each local in the frame to its
    allocation in the source, where the [[validator]] checked
    the size. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Plan Fuse FrameSlots Abi Amd64Layout.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Looking through a successful pass

    Several compiler passes map a partial function over a list.
    If the pass succeeds, every input has an output, and every
    output comes from some input. We use both directions to
    follow blocks and instructions through the compiler. *)

Lemma all_some_in {A B} (f : A -> option B) xs ys x :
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

Lemma all_some_out {A B} (f : A -> option B) xs ys y :
  all_some f xs = Some ys -> In y ys ->
  exists x, In x xs /\ f x = Some y.
Proof.
  revert ys. induction xs as [|a xs IH]; intros ys Done Here.
  - injection Done as <-. contradiction.
  - cbn [all_some] in Done. destruct (f a) as [b|] eqn:One; [|discriminate].
    destruct (all_some f xs) as [tail|]; [|discriminate]. injection Done as <-.
    destruct Here as [<-|Rest].
    + exists a. split; [now left|exact One].
    + destruct (IH tail eq_refl Rest) as [x [At Found]].
      exists x. split; [now right|exact Found].
Qed.

(** ## The size in the source

    Validation checks every instruction, including those in
    unreachable blocks. Removing source locations and changing
    scheduled checks leave each local allocation intact. *)

Lemma validated_inst md f b i :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In i (b_insts b) -> Validate.valid_inst md (Validate.temp_defs f) i = true.
Proof.
  unfold Validate.valid. intros Valid Fn Block Inst.
  destruct (existsb _ md); [discriminate|]. injection Valid as Valid.
  unfold Validate.valid_items in Valid. apply andb_true_iff in Valid as [_ Items].
  apply forallb_forall with (x := IFunc f) in Items; [|exact Fn].
  change (Validate.valid_func md f = true) in Items.
  unfold Validate.valid_func in Items.
  destruct (fn_blocks f) as [|first bs]; [contradiction|].
  destruct (block_intervals (first :: bs)); [|discriminate].
  apply andb_true_iff in Items as [Items _]. apply andb_true_iff in Items as [_ Blocks].
  apply forallb_forall with (x := b) in Blocks; [|exact Block].
  unfold Validate.valid_block in Blocks. repeat rewrite andb_true_iff in Blocks.
  destruct Blocks as [[[_ Instructions] _] _].
  now apply forallb_forall with (x := i) in Instructions.
Qed.

Local Lemma prepared_local ins x n :
  In (LocalAlloc x n) (prepared_insts ins) -> In (LocalAlloc x n) ins.
Proof.
  unfold prepared_insts. rewrite in_flat_map. intros [i [At Here]].
  cut (i = LocalAlloc x n).
  { intro Same. now rewrite <- Same. }
  repeat match type of Here with
  | In _ (match ?v with _ => _ end) => destruct v
  end; try contradiction; destruct Here as [E|[]]; congruence.
Qed.

Local Lemma step_local single pr i rest take x n :
  fused_step single pr i rest = Some (FPlain (LocalAlloc x n), take) ->
  i = LocalAlloc x n.
Proof.
  unfold fused_step. intro Step.
  match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _) in Step; [|discriminate].
    destruct (proven_access _ _ _ _); discriminate.
  - unfold fused_inst in Step.
    repeat match type of Step with
    | (match ?v with _ => _ end) = _ => destruct v
    end; congruence.
Qed.

Local Lemma fused_local single ins pr acc code x n :
  fused_insts single ins pr acc = Some code ->
  In (FPlain (LocalAlloc x n)) code ->
  In (FPlain (LocalAlloc x n)) acc \/ In (LocalAlloc x n) ins.
Proof.
  intro Run. remember (length ins) as fuel.
  assert (Len : (length ins <= fuel)%nat) by (subst; apply Nat.le_refl).
  clear Heqfuel. revert ins pr acc Run Len.
  induction fuel as [|fuel IH]; intros [|i rest] pr acc Run Len Here.
  1,3: injection Run as <-; unfold rev' in Here; rewrite <- rev_alt, <- in_rev in Here; now left.
  - inversion Len.
  - cbn [fused_insts] in Run.
    destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step in Run; [|discriminate].
    apply le_S_n in Len.
    destruct take, rest as [|j rest]; cbn [fst snd] in Run;
      destruct (IH _ _ _ Run ltac:(first [exact Len|exact (Nat.le_trans _ _ _
        (Nat.le_succ_diag_r _) Len)]) Here) as [[Eq|Prev]|Tail].
    all: try (left; exact Prev).
    all: try (right; left; subst fi; exact (step_local _ _ _ _ _ _ _ Step)).
    all: right; right; first [exact Tail|now right].
Qed.

Local Lemma local_size md f bs fb x n :
  Validate.valid md = Some true -> In (IFunc f) md ->
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  In fb bs -> In (FPlain (LocalAlloc x n)) (fb_insts fb) -> 0 <= n.
Proof.
  intros Valid Fn Fused Block Here. unfold fused_blocks in Fused.
  destruct (all_some_out _ _ _ _ Fused Block) as [b [At Emit]].
  apply in_map_iff in At as [source [<- Source]].
  cbn [prepared_block b_insts] in Emit.
  destruct (fused_insts _ _ _ _) as [code|] eqn:Run in Emit; [|discriminate].
  injection Emit as <-.
  destruct (fused_local _ _ _ _ _ _ _ Run Here) as [Miss|Raw]; [contradiction|].
  pose proof (validated_inst _ _ _ _ Valid Fn Source (prepared_local _ _ _ Raw)) as Size.
  apply andb_true_iff in Size as [Size _]. exact (proj1 (Z.leb_le _ _) Size).
Qed.

(** ## The keys in the frame

    The keys for temporaries are distinct from the keys for
    local objects. Thus any local in the frame comes from an
    allocation in one of the fused blocks. *)

Local Lemma storage_no_local sites ps bs temps keys lowers aliases x n :
  temp_storage sites ps bs temps = Some (keys,lowers,aliases) ->
  ~ In (KLocal x n) keys.
Proof.
  unfold temp_storage. destruct sites as [|site sites].
  - destruct (temp_slots _ _ _); [|discriminate].
    intros Done. injection Done as <- <- <-. rewrite !in_app_iff.
    intros [Here|[Here|Here]]; apply in_map_iff in Here as [i [Eq _]]; discriminate.
  - destruct (existsb _ _); [discriminate|].
    intros Done. injection Done as <- <- <-.
    intro Here. apply in_map_iff in Here as [t [Eq _]]. discriminate.
Qed.

Theorem validated_locals sy md f p :
  Validate.valid md = Some true -> In (IFunc f) md ->
  lower_function sy f = Some p -> locals_sized p.
Proof.
  unfold lower_function. intros Valid Fn Done.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. injection Done as <-.
  unfold frame_of in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys lowers] aliases]|] eqn:Storage in Frame;
    [|discriminate]. injection Frame as <- <- <-.
  intros x n Key. cbn [pl_frame fr_plain] in Key.
  rewrite !in_app_iff in Key.
  destruct Key as [K|[K|[K|[K|K]]]].
  - now destruct (storage_no_local _ _ _ _ _ _ _ x n Storage K).
  - apply in_map_iff in K as [sh [Eq _]]. discriminate.
  - discriminate.
  - discriminate.
  - rewrite !in_app_iff in K. destruct K as [K|[K|K]].
    + destruct ret; cbn [In] in K; intuition discriminate.
    + apply in_map_iff in K as [buf [Eq _]]. discriminate.
    + apply in_map_iff in K as [[y m] [Eq Here]]. injection Eq as <- <-.
      apply in_flat_map in Here as [fb [Block Ins]].
      apply in_flat_map in Ins as [fi [At From]].
      destruct fi as [i| | |]; try contradiction. destruct i; try contradiction.
      destruct From as [Eq|[]]. injection Eq as <- <-.
      exact (local_size _ _ _ _ _ _ Valid Fn Fused Block At).
Qed.
