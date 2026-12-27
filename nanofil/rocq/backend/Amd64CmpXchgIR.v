(** The [[raw-access|raw]] compare-and-exchange returns the old value
    on both paths. The evaluator binds that value in the environment
    and carries the resulting memory to the next instruction. This
    step is common to integer and pointer exchanges. *)

From Stdlib Require Import ZArith List.
From Nanofil Require Import Term Syntax Maps Values Memory Ops Semantics.
From Backend Require Import Amd64IR.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The address comes from the proof temporary bound by the
    preceding [[check]]. Both operands are evaluated in the same
    environment before the destination is assigned. *)
Lemma cas_step ge cfg b rest j e m q a c d k t expect new ev nv result m' :
  raw_address a 0 = a ->
  lookup q e = Some (WPtr (mkPtr a c)) ->
  value_x ge e k expect = Some ev -> value_x ge e k new = Some nv ->
  cas_res t k m a c ev nv = Some (RVal result,m') ->
  step ge (at_code cfg b (Let d k (RawCas t 0) [Tmp q; expect; new] :: rest) j e m) =
    Next (at_code cfg b rest j (put d result e) m').
Proof.
  intros W Q E N Cas.
  cbn [step at_code c_frame c_mem fr_at fr_doomed inst_step fr_env fr_locals
       op_arg_classes map2_option].
  rewrite E, N. cbn [value_x]. rewrite Q.
  cbn [word_at_class op_res op_res_int ptr_addr ptr_cap].
  rewrite W, Cas. destruct k; reflexivity.
Qed.
