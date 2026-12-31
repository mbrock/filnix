(** Each lowering pass can erase definitions or combine instructions.
    We count the missing results and recover a scan whenever none of
    those results occupies a register. A later proof can then use
    [[ssa]] once for the whole function, rather than once per pass. *)

From Stdlib Require Import List Permutation.
From Nanofil Require Import Term Maps Syntax Cfg Semantics Validate.
From Backend Require Import Asm Plan Fuse Abi Layout Regs Amd64StaticUsesLines
  Located LocatedAllocation LocatedGraph LocatedScan LocatedBranch LocatedFlight.
Import ListNotations.
Local Open Scope list_scope.

(** Direct calls, getters and variadic reads have not yet acquired their ABI actions.
    We record the call here so the scan protects live registers. *)
Definition fused_event fi := Event (fun n => In n (finst_uses fi)) (map fst (finst_defs fi))
  (match fi with
   | FPlain (Call _ _ _) | FPlain (Let _ P Copy [Global _])
   | FPlain (Let _ _ VaArg [_]) => RCallAfterReads
   | FPlain (Let _ W (Setjmp _) [_; _]) => RCallDuringReads
   | _ => pinst_call (PInst fi)
   end).
Definition stage pm (src dst : list event) := exists gone,
  Permutation (flat_map results src) (flat_map results dst ++ gone) /\
  (unplaced pm gone -> forall tm rm bs ins outs before after,
    scan pm tm rm bs ins outs dst before after -> scan pm tm rm bs ins outs src before after).

Lemma consecutive pm xs ys zs : stage pm xs ys -> stage pm ys zs -> stage pm xs zs.
Proof.
  intros (ds & D & First) (cs & C & Second). exists (cs ++ ds). split.
  - rewrite app_assoc. eapply Permutation_trans; [exact D|]. now apply Permutation_app_tail.
  - intros Gone tm rm bs ins outs before after Run. apply First.
    + intros n r R I. apply (Gone _ _ R). apply in_or_app. now right.
    + apply Second; [|exact Run]. intros n r R I. apply (Gone _ _ R). apply in_or_app. now left.
Qed.

(** Each pass sees the same source block and the same function-wide
    table of auxiliary reads. We retain the original block so the
    validator can identify proof operands before preparation. *)
Definition source_block md f pl rc fs b :=
  In (IFunc f) md /\ lower_function (module_symbols md) f = Some pl /\
  allocated_context (module_symbols md) f pl = Some rc /\
  fused_blocks (fn_params f) (fn_blocks f) = Some fs /\ In b (fn_blocks f).

Definition fuses f b fis :=
  fused_insts (single_proofs (fn_params f) (map prepared_block (fn_blocks f)))
    (prepared_insts (b_insts b)) proofs_empty [] = Some fis.

Definition prepare_statement md := forall f pl rc fs b,
  source_block md f pl rc fs b ->
  stage (allocated_placement f pl rc) (map source_event (b_insts b))
    (map source_event (prepared_insts (b_insts b))).

Definition fuse_statement md := forall f pl rc fs b fis,
  source_block md f pl rc fs b -> fuses f b fis ->
  stage (allocated_placement f pl rc) (map source_event (prepared_insts (b_insts b)))
    (map fused_event fis).

Definition abi_statement md := forall f pl rc fs b fis payload pis,
  source_block md f pl rc fs b -> fuses f b fis ->
  all_some (lower_inst (module_symbols md) payload (auxiliary_reads fs)) fis = Some pis ->
  stage (allocated_placement f pl rc) (map fused_event fis) (map plan_event pis).
