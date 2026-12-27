(** We connect a reused pointer load in a compiled function to
    every read that it can attempt. The first three reads need
    no information about incoming jumps. The final address read
    follows a label, so we check that control can enter the
    lookup only at the beginning. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64LoopGuard
  Amd64LoopAttempt Amd64NativeReuseSetup Amd64NativeReuse Amd64NativeReusePlan
  Amd64NativeReuseSites Amd64PointerReadAttemptState Amd64PointerReadAttemptEntry
  Amd64PointerReadAttempt Amd64NativeReuseFlight Amd64NativeReusePointer.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The lookup in the emitted code

    We recover the pointer and the signed offset from the same
    access in the final IR. At the machine level the emitter
    reads the address from its home and the [[lower]] word from
    its root before adding that offset. *)

Definition reuse_read_site f pl code pb d delta es place :=
  let ac := ALoadPointer d delta es place in
  exists p pre em i post,
    place = AtValue p /\ es = load_effects /\
    (-2147483648 <= delta <= 2147483647)%Z /\
    reuse_origin f pb ac p /\ reuse_emission f pl em /\
    code = pre ++ reuse_lines em (pb_label pb) i ac ++ post /\
    forall rt hs entry s part n v,
      let first := List.length pre in
      let lo := lookup_first first em p delta in
      (read_entry code entry lo part \/
       private_read_labels code entry lo (reuse_context em) (pb_label pb) (decimal i)) ->
      arrives rt hs entry code s n (lo + read_offset part) v ->
      reuse_read_attempt rt hs entry code s first em p delta part n v.

Lemma reuse_read_implementation f pl code pb d delta es place :
  reuse_implementation f pl code pb (ALoadPointer d delta es place) ->
  reuse_read_site f pl code pb d delta es place.
Proof.
  intros (p & pre & em & i & post & Place & Kind & Off & Origin & Use & Code & _).
  change (place = AtValue p) in Place. change (es = load_effects) in Kind.
  subst place es. exists p,pre,em,i,post.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Off|].
  split; [exact Origin|]. split; [exact Use|]. split; [exact Code|].
  intros rt hs entry s part n v first lo Safe Seen.
  assert (Here : placed_at code first (reuse_lines em (pb_label pb) i
    (ALoadPointer d delta load_effects (AtValue p)))).
  { rewrite Code. apply placed_in_piece. }
  eapply attempted_reuse_read; [exact Here| |exact Seen].
  destruct Safe as [Checked|Private]; [exact Checked|].
  destruct (reuse_read_lines em (pb_label pb) i p d delta) as (rest & Lines).
  rewrite Lines in Here.
  destruct (placed_split _ _ _ _ Here) as [_ Body].
  destruct (placed_split _ _ _ _ Body) as [Region _].
  intros _. exact (private_read_entry _ _ _ _ _ _ Region Private).
Qed.

(** The argument covers each pointer load selected for reuse in
    the plan of any emitted function. It applies to both the
    register and the stack emitter. *)
Definition native_reuse_reads md outputs :=
  forall ordinal f pl code pb d delta es place,
    nth_error md ordinal = Some (IFunc f) ->
    nth_error outputs ordinal = Some [code] ->
    lower_function (module_symbols md) f = Some pl ->
    In pb (pl_blocks pl) ->
    In (PInst (FReused (ALoadPointer d delta es place))) (pb_insts pb) ->
    reuse_read_site f pl code pb d delta es place.

Theorem emitted_reuse_reads md outputs :
  native_reuses md outputs -> native_reuse_reads md outputs.
Proof.
  intros Reuses ordinal f pl code pb d delta es place Item Piece Lower Block Here.
  destruct (Reuses _ _ Item) as (pl' & code' & Out & Plan & _ & Sites).
  rewrite Piece in Out. injection Out as <-.
  rewrite Lower in Plan. injection Plan as <-.
  apply reuse_read_implementation. exact (Sites _ _ Block Here).
Qed.
