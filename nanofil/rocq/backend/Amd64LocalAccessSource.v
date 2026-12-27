(** A local [[check]] names a stack object. We find that
    object's declaration in the entry block and follow the
    declaration through fusion into the plan for the frame.
    The size on the key is the size that the IR declared. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Dominance.
From Nanofil Require Validate.
From Backend Require Import Plan Fuse FrameSlots Abi Amd64Lowering Amd64ProofPrefix
  Amd64ReusedPlan.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The validator's declaration table

    The [[validator]] numbers instructions in the entry block.
    It saves the instruction number of each allocation in a
    table and consults that table at every local check. *)

Local Lemma checked_locals md f :
  Validate.valid md = Some true -> In (IFunc f) md -> Validate.valid_locals f = true.
Proof.
  unfold Validate.valid. intros Valid Fn.
  destruct (existsb _ md); [discriminate|]. injection Valid as Valid.
  unfold Validate.valid_items in Valid. apply andb_true_iff in Valid as [_ Items].
  apply forallb_forall with (x := IFunc f) in Items; [|exact Fn].
  change (Validate.valid_func md f = true) in Items.
  unfold Validate.valid_func in Items.
  destruct (fn_blocks f) as [|first bs]; [discriminate|].
  destruct (block_intervals (first :: bs)); [|discriminate].
  apply andb_true_iff in Items as [Items _].
  apply andb_true_iff in Items as [Items _]. now apply andb_true_iff in Items as [_ Items].
Qed.

Local Lemma fold_true (step : bool * Z -> inst -> bool * Z) xs i :
  forall acc, fst (fold_left step xs acc) = true -> In i xs ->
  (forall j a, fst (step (false,j) a) = false) ->
  exists j, fst (step (true,j) i) = true.
Proof.
  intros acc Run Member Stays. revert acc Run Member.
  assert (Kept : forall tail a, fst (fold_left step tail a) = true -> fst a = true).
  { induction tail as [|x tail IH]; intros [ok j] Run; [exact Run|].
    cbn [fold_left] in Run. specialize (IH _ Run).
    destruct ok; [reflexivity|]. now rewrite Stays in IH. }
  induction xs as [|x xs IH]; intros [ok j] Run Member; [contradiction|].
  cbn [fold_left] in Run.
  destruct Member as [<-|InTail]; [|exact (IH _ Run InTail)].
  pose proof (Kept _ _ Run) as Accepted.
  destruct ok; [now exists j|]. now rewrite Stays in Accepted.
Qed.

Local Definition remember_decl (acc : list (name * Z) * Z) (i : inst) :=
  let '(ds,j) := acc in
  match i with
  | LocalAlloc x _ => (ds ++ [(x,j)],j+1)
  | _ => (ds,j+1)
  end.

Local Lemma declared_by ins id at_ :
  forall ds j, In (id,at_) (fst (fold_left remember_decl ins (ds,j))) ->
  In (id,at_) ds \/ exists extent, In (LocalAlloc id extent) ins.
Proof.
  induction ins as [|i ins IH]; intros ds j Member; [now left|].
  cbn [fold_left] in Member.
  destruct (remember_decl (ds,j) i) as [next k] eqn:Step.
  destruct (IH _ _ Member) as [Prev|[extent Here]].
  - destruct i; injection Step as <- <-; try now left.
    apply in_app_iff in Prev as [Prev|[Eq|[]]]; [now left|].
    injection Eq as <- <-. right. eexists. now left.
  - right. exists extent. now right.
Qed.

Lemma local_declaration md f b q id off n r al :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  In (Let q A (CheckLocal id off n r al) []) (b_insts b) ->
  setjmp_func f = false /\
  exists extent, In (id,extent) (local_objects f) /\
    0 <= extent < 2 ^ 31 /\
    forall other, In (id,other) (local_objects f) -> other = extent.
Proof.
  intros Valid Fn Block Check.
  pose proof (checked_locals _ _ Valid Fn) as Locals.
  unfold Validate.valid_locals in Locals.
  rewrite !andb_true_iff in Locals. destruct Locals as [[Unique Stack] Blocks].
  destruct (fn_blocks f) as [|entry rest] eqn:Body; [contradiction|].
  apply andb_true_iff in Blocks as [_ Each].
  apply forallb_forall with (x := b) in Each; [|exact Block].
  set (ds := fst (fold_left remember_decl (b_insts entry) ([],0))).
  fold remember_decl ds in Each.
  destruct (fold_true _ _ _ _ Each Check ltac:(intros; reflexivity)) as [j Seen].
  cbn [fst andb] in Seen. destruct (lookup id ds) as [at_|] eqn:Find; [|discriminate].
  destruct (lookup_some_in _ _ _ _ Find) as (id' & Same & Here).
  apply name_eqb_true in Same. subst id'.
  destruct (declared_by _ _ _ _ _ Here) as [Miss|[extent Alloc]]; [contradiction|].
  assert (Entry : In entry (fn_blocks f)) by (rewrite Body; now left).
  pose proof (validated_inst _ _ _ _ Valid Fn Entry Alloc) as Well.
  cbn [Validate.valid_inst] in Well. rewrite andb_true_iff, !Z.leb_le in Well.
  assert (Obj : In (id,extent) (local_objects f)).
  { unfold local_objects. apply in_flat_map. exists entry. split; [exact Entry|].
    apply in_flat_map. exists (LocalAlloc id extent). split; [exact Alloc|now left]. }
  split.
  - destruct (local_objects f); [contradiction|]. now apply negb_true_iff.
  - exists extent. split; [exact Obj|]. split; [lia|].
    intros other Member.
    pose proof (lookup_rev_unique _ _ _ _ Unique Obj).
    pose proof (lookup_rev_unique _ _ _ _ Unique Member). congruence.
Qed.

(** ## Fusion preserves allocations

    Fusion can consume two instructions in one step. The
    second instruction in such a pair must be an access or
    call, so it cannot be the declaration we are following. *)

Local Lemma cannot_consume single pr i id extent rest fi :
  fused_step single pr i (LocalAlloc id extent :: rest) <> Some (fi,true).
Proof.
  unfold fused_step.
  match goal with
  | |- (match ?found with _ => _ end) <> _ => destruct found as [[[q offset] p]|]
  end.
  - destruct (_ && _); [|discriminate].
    destruct (proven_access _ _ _ _); discriminate.
  - unfold fused_inst.
    repeat match goal with
    | |- (match ?v with _ => _ end) <> _ => destruct v; try discriminate
    end; discriminate.
Qed.

Local Lemma keeps_declaration single ins pr acc code id extent :
  fused_insts single ins pr acc = Some code -> In (LocalAlloc id extent) ins ->
  In (FPlain (LocalAlloc id extent)) code.
Proof.
  revert ins pr acc. fix IH 1. intros [|i rest] pr acc Run Member; [contradiction|].
  rewrite fused_cons in Run. destruct Member as [->|Member].
  - cbn [fused_step reusable fused_inst not_emitted] in Run.
    exact (fused_member _ _ _ _ _ _ Run (or_introl eq_refl)).
  - destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step; [|discriminate].
    destruct take; [|exact (IH rest _ _ Run Member)].
    destruct rest as [|j rest]; [contradiction|].
    destruct Member as [->|Tail]; [|exact (IH rest _ _ Run Tail)].
    now destruct (cannot_consume _ _ _ _ _ _ _ Step).
Qed.

Local Lemma fused_declaration f bs id extent :
  fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
  (In (id,extent) (local_objects f) <->
    exists fb, In fb bs /\ In (FPlain (LocalAlloc id extent)) (fb_insts fb)).
Proof.
  unfold local_objects, fused_blocks. intro Fused. split.
  - intros Here.
    apply in_flat_map in Here as (b & Block & Inst).
    apply in_flat_map in Inst as (i & Here & Alloc).
    assert (Same : i = LocalAlloc id extent).
    { destruct i; try contradiction. destruct Alloc as [Eq|[]]. now injection Eq as <- <-. }
    subst i.
    destruct (all_some_in _ _ _ (prepared_block b) Fused (in_map _ _ _ Block))
      as (fb & Emit & Out).
    cbn [prepared_block b_insts] in Emit.
    destruct (fused_insts _ _ _ _) as [code|] eqn:Run in Emit; [|discriminate].
    injection Emit as <-. eexists. split; [exact Out|].
    eapply keeps_declaration; [exact Run|].
    unfold prepared_insts. apply in_flat_map. exists (LocalAlloc id extent).
    split; [exact Here|now left].
  - intros (fb & Block & Here).
    destruct (all_some_out _ _ _ _ Fused Block) as [b [At Emit]].
    apply in_map_iff in At as [source [<- Source]].
    cbn [prepared_block b_insts] in Emit.
    destruct (fused_insts _ _ _ _) as [code|] eqn:Run in Emit; [|discriminate].
    injection Emit as <-.
    destruct (Amd64Lowering.fused_local _ _ _ _ _ _ _ Run Here)
      as [Miss|Raw]; [contradiction|].
    apply in_flat_map. exists source. split; [exact Source|].
    apply in_flat_map. exists (LocalAlloc id extent).
    split; [exact (Amd64Lowering.prepared_local _ _ _ Raw)|now left].
Qed.

(** ## The key in the frame

    The plan has separate keys for spilled temporaries and
    named objects. Every key for a named object comes from a
    declaration, and every declaration contributes such a key. *)

Theorem local_key sy f pl id extent :
  lower_function sy f = Some pl ->
  (In (KLocal id extent) (fr_plain (pl_frame pl)) <-> In (id,extent) (local_objects f)).
Proof.
  unfold lower_function. intro Done.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _); [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [[[fr payload] locals]|] eqn:Frame; [|discriminate].
  destruct (all_some _ _); [|discriminate].
  destruct (public_object _); [|discriminate]. injection Done as <-.
  unfold frame_of in Frame.
  destruct (temp_storage _ _ _ _) as [[[keys lowers] aliases]|] eqn:Storage in Frame;
    [|discriminate]. injection Frame as <- <- <-.
  cbn [pl_frame fr_plain]. rewrite (fused_declaration _ _ _ _ Fused).
  rewrite !in_app_iff. split.
  - intros [K|[K|[K|[K|K]]]].
    + now destruct (Amd64Lowering.storage_no_local _ _ _ _ _ _ _ id extent Storage K).
    + apply in_map_iff in K as [sh [Eq _]]. discriminate.
    + discriminate.
    + discriminate.
    + rewrite !in_app_iff in K. destruct K as [K|[K|K]].
      * destruct ret; cbn [In] in K; intuition discriminate.
      * apply in_map_iff in K as [buf [Eq _]]. discriminate.
      * apply in_map_iff in K as [[y m] [Eq Here]]. injection Eq as <- <-.
        apply in_flat_map in Here as [fb [Block Ins]].
        apply in_flat_map in Ins as [fi [At From]].
        destruct fi as [i| | |]; try contradiction. destruct i; try contradiction.
        destruct From as [Eq|[]]. injection Eq as <- <-. now exists fb.
  - intros (fb & Block & Here). do 4 right. rewrite !in_app_iff. right. right.
    apply in_map_iff. exists (id,extent). split; [reflexivity|].
    apply in_flat_map. exists fb. split; [exact Block|].
    apply in_flat_map. exists (FPlain (LocalAlloc id extent)). split; [exact Here|now left].
Qed.
