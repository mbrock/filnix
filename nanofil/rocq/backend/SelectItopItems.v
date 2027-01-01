(** An integer supplies an address but no [[capability]]. The checked
    IR expresses this conversion as a [[flight]] that clears the lower
    word. A raw integer-to-pointer operation cannot reach selection. *)
From Stdlib Require Import List.
From Nanofil Require Import Syntax Validate.
From Backend Require Import Plan Fuse Abi Layout Regs Amd64Survives Amd64Lowering
  Amd64Compiled SelectDriver SelectLayout SelectWindows.
From Backend Require SelectOrigin SelectObligations.
Import ListNotations.

(** A plain instruction in a compiled block must have survived fusion
    on its own. The first instruction of its source interval therefore
    passed the fusion check with some proof table and suffix. *)
Lemma survived sy f pl eb idx i : lower_function sy f = Some pl ->
  In eb (allocated_blocks pl) -> In (EPlain idx (PInst (FPlain i))) (eb_insts eb) ->
  exists single pr rest result, fused_step single pr i rest = Some result.
Proof.
  intros Low B Op. destruct (SelectOrigin.block_source _ _ _ _ Low B) as (b & gs & _ & _ & _ & _ & Code & _ & _ & Groups).
  rewrite Code in Op. pose proof (intervals_cover gs Groups) as Cover.
  assert (Chunk : selected_chunk [i] (EPlain idx (PInst (FPlain i)))).
  { clear -Cover Op. induction Cover as [|xs y rest ys Pick More IH]; [contradiction|].
    destruct Op as [->|InTail]; [|exact (IH InTail)].
    now rewrite (plain_chunk _ _ _ Pick) in Pick. }
  inversion Chunk as [xs j p Plan|xs ys reads j p q e A B' Flight]; subst.
  - destruct Plan as (fi & symbols & payload & reads & F & _).
    inversion F as [single pr src rest inst take Step]; subst. do 4 eexists. exact Step.
  - unfold try_fuse_flight in Flight. repeat match type of Flight with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate.
Qed.

Theorem excluded md os x n eb off idx d k args :
  valid md = Some true -> force_pieces (module_code_allocated md) = Some os ->
  In x (items md) -> action x = Instruction n eb off (EPlain idx (PInst (FPlain (Let d k Itop args)))) -> False.
Proof.
  intros V Built Member Act. apply (SelectObligations.enumerated Built) in Member as
    (i & f & pl & rc & code & a & At & _ & Low & _ & _ & _ & -> & Need).
  cbn [action] in Act. subst a.
  destruct Need as [Eq|[[_ Eq]|(j & block & Block & [[_ Eq]|[(pos & op & Op & Eq)|Eq]])]]; try discriminate.
  injection Eq as <- <- <- <-.
  apply nth_error_In in Block. apply nth_error_In in Op.
  destruct (SelectOrigin.plain_source _ _ _ _ _ _ Low Block Op) as (b & raw & Here & Src & Prep).
  assert (Raw : raw = Let d k Itop args).
  { unfold prepared_check in Prep. repeat match type of Prep with
    | (match ?v with _ => _ end) = _ => destruct v
    end; discriminate || exact Prep. }
  subst raw. pose proof (validated_inst _ _ _ _ V (nth_error_In _ _ At) Here Src) as U.
  destruct (survived _ _ _ _ _ _ Low Block Op) as (single & pr & rest & result & Step).
  destruct k; try discriminate; cbn [valid_inst] in U; repeat rewrite Bool.andb_true_iff in U;
    destruct U as [[[_ Bad] _] _]; discriminate.
Qed.
