(** We trace every reuse in a lowered function back to the
    raw instruction that requested it. Fusion selects a proof
    operand and checks that the signed byte offset fits.
    This argument includes blocks the interpreter never reaches. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg.
From Nanofil Require Validate.
From Backend Require Import Plan FrameSlots Abi Layout EmitInst Fuse Amd64Lowering
  Amd64ReusedEvidence.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Which accesses can use an earlier check

    A scalar load or store can use a prior [[check]]. A pointer
    load can do so only when it uses the ordinary shadow protocol.
    The compiler keeps a guard beside every [[cas]]. *)

Definition reusable_kind ac :=
  match ac with
  | ALoad _ _ _ _ _ | AStore _ _ _ _ => True
  | ALoadPointer _ _ es _ => es = load_effects
  | _ => False
  end.

Local Lemma ordinary_load es :
  effects_eqb es load_effects = true -> es = load_effects.
Proof.
  destruct es as [|a [|b [|c [|d rest]]]]; try discriminate.
  destruct a; try discriminate. destruct b; try discriminate.
  destruct c; try discriminate. reflexivity.
Qed.

Lemma reusable_selection raw q off p ac :
  reusable raw = Some (q,off) ->
  proven_access Heap raw q (AtValue p) = Some ac ->
  access_place ac = AtValue p /\ access_offset ac = off /\ reusable_kind ac /\
  exists x need, Validate.raw_access raw = Some (q,x,off,need).
Proof.
  intros Reuse Access. unfold reusable in Reuse.
  repeat match type of Reuse with
  | (if effects_eqb ?es load_effects then _ else _) = _ =>
      destruct (effects_eqb es load_effects) eqn:Protocol; [apply ordinary_load in Protocol; subst es|discriminate]
  | (match ?t with _ => _ end) = _ => destruct t; try discriminate
  end.
  all: injection Reuse as <- <-.
  all: cbn [proven_access] in Access; unfold name_eqb in Access; rewrite term_eqb_refl in Access.
  all: injection Access as <-; repeat split; try (eexists _, _; reflexivity).
Qed.

(** The first table contains facts still live in this block.
    The second table contains proofs whose operands were defined
    only once in the function. *)
Definition reuse_selection single raw ac :=
  exists q p off pr,
    reusable raw = Some (q,off) /\ reuse_choice single pr q p off /\
    proven_access Heap raw q (AtValue p) = Some ac.

Local Lemma selected_step single pr raw rest ac take :
  fused_step single pr raw rest = Some (FReused ac,take) -> reuse_selection single raw ac.
Proof.
  unfold fused_step. intro Step.
  match type of Step with
  | (match ?found with _ => _ end) = _ => destruct found as [[[q offset] p]|] eqn:Found
  end.
  - destruct (_ && _) eqn:Bound in Step; [|discriminate].
    destruct (proven_access _ _ _ _) as [a|] eqn:Access; [|discriminate].
    injection Step as <- _. rewrite andb_true_iff, !Z.leb_le in Bound.
    destruct (reusable raw) as [[q' off]|] eqn:Reuse in Found; [|discriminate].
    exists q,p,offset,pr. split; [|split; [split; [|exact Bound]|exact Access]].
    all: unfold proof_operand; destruct (nm_find q' (by_q pr)) eqn:Local in Found;
      [|destruct (nm_find q' single) eqn:Once in Found; [|discriminate]];
      injection Found as -> -> <-; try rewrite Local; first [assumption|reflexivity].
  - unfold fused_inst in Step.
    repeat match type of Step with
    | (match ?t with _ => _ end) = _ => destruct t; try discriminate
    end.
Qed.

(** ## The instruction in the original block

    Fusion consumes one or two instructions per step and reverses
    its accumulator at the end. Every reuse in that accumulator
    came from one step that selected the same access. *)

Local Lemma fused_reuse single ins pr acc code ac :
  fused_insts single ins pr acc = Some code -> In (FReused ac) code ->
  In (FReused ac) acc \/ exists raw, In raw ins /\ reuse_selection single raw ac.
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
        (Nat.le_succ_diag_r _) Len)]) Here) as [[Eq|Prev]|[raw [At From]]].
    all: try (left; exact Prev).
    all: try (right; exists i; split; [now left|subst fi; eapply selected_step; exact Step]).
    all: right; exists raw; split; [right; first [exact At|now right]|exact From].
Qed.

Local Lemma prepared_reuse ins raw q off :
  reusable raw = Some (q,off) ->
  In raw (prepared_insts ins) -> In raw ins.
Proof.
  intros Reuse Here. unfold prepared_insts in Here. apply in_flat_map in Here as (i & At & Kept).
  cut (i = raw); [intro Eq; now rewrite <- Eq|].
  repeat match type of Kept with
  | In _ (match ?t with _ => _ end) => destruct t
  end; try contradiction; destruct Kept as [<-|[]]; try reflexivity; discriminate.
Qed.

Local Lemma lowered_reuse sy payload fi ac :
  lower_inst sy payload fi = Some (PInst (FReused ac)) -> fi = FReused ac.
Proof.
  unfold lower_inst. intro Lower.
  repeat match type of Lower with
  | (match ?t with _ => _ end) = _ => destruct t; try discriminate
  end; congruence.
Qed.

Definition reuse_origin f pb ac p :=
  let single := single_proofs (fn_params f) (map prepared_block (fn_blocks f)) in
  let off := access_offset ac in
  exists b raw q x need pr,
    In b (fn_blocks f) /\ b_label b = pb_label pb /\ In raw (b_insts b) /\
    Validate.raw_access raw = Some (q,x,off,need) /\
    reusable raw = Some (q,off) /\ reuse_choice single pr q p off /\
    proven_access Heap raw q (AtValue p) = Some ac.

(** The selected pointer and offset come from the same raw
    instruction in the corresponding block of the final IR.
    No execution of the interpreter is needed for this fact. *)
Theorem planned_reuse sy f pl pb ac :
  lower_function sy f = Some pl -> In pb (pl_blocks pl) ->
  In (PInst (FReused ac)) (pb_insts pb) ->
  exists p, access_place ac = AtValue p /\ reusable_kind ac /\
    -2147483648 <= access_offset ac <= 2147483647 /\ reuse_origin f pb ac p.
Proof.
  unfold lower_function. intros Done Block Here.
  destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  destruct (signature _ _) as [sig|]; [|discriminate].
  destruct (return_protocol _) as [ret|]; [|discriminate].
  destruct (frame_of _ _ _ _) as [frame|]; [|discriminate].
  destruct (all_some _ _) as [blocks|] eqn:Lower; [|discriminate].
  destruct (public_object _) as [obj|]; [|discriminate]. injection Done as <-.
  destruct (all_some_out _ _ _ _ Lower Block) as (fb & Member & Converted).
  unfold lower_block in Converted.
  destruct (all_some _ _) as [pis|] eqn:Inst in Converted; [|discriminate].
  injection Converted as <-.
  destruct (all_some_out _ _ _ _ Inst Here) as (fi & At & Item).
  apply lowered_reuse in Item. subst fi.
  unfold fused_blocks in Fused.
  destruct (all_some_out _ _ _ _ Fused Member) as (prepared & Start & Emit).
  apply in_map_iff in Start as (b & <- & Source).
  cbn [prepared_block b_insts] in Emit.
  destruct (fused_insts _ _ _ _) as [code|] eqn:Run in Emit; [|discriminate].
  injection Emit as <-.
  destruct (fused_reuse _ _ _ _ _ _ Run At) as [Miss|[raw [Use Found]]]; [contradiction|].
  destruct Found as (q & p & off & pr & Reuse & Choice & Access).
  destruct (reusable_selection _ _ _ _ _ Reuse Access)
    as (Place & <- & Kind & x & need & Raw).
  exists p. split; [exact Place|]. split; [exact Kind|]. split; [exact (proj2 Choice)|].
  exists b,raw,q,x,need,pr.
  split; [exact Source|]. split; [reflexivity|].
  split; [exact (prepared_reuse _ _ _ _ Reuse Use)|]. auto.
Qed.
