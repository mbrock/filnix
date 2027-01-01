(** The interpreter takes the first block with a given label, while
    the emitter keeps the last one. Validation makes the labels unique,
    and lowering preserves each block's [[phi]] nodes. We can therefore
    read the incoming assignments directly from the source block. *)
From Stdlib Require Import List Bool String.
From Nanofil Require Import Term Maps Syntax Semantics Validate Walk Dominance.
From Backend Require Import Plan Layout Emit Regs Amd64StaticUsesLines Amd64Survives
  Amd64EmitAllocation Amd64WordContract Amd64BlockNames.
From Backend Require LocatedLive LocatedBindings.
Import ListNotations.
Local Open Scope string_scope.

Lemma target md sy f pl rc l b : valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  find_block l (fn_blocks f) = Some b -> block_phis (rc_cx rc) l = Some (b_phis b).
Proof.
  intros V M L C Found. apply find_block_in in Found as [Member Name].
  destruct (LocatedLive.facts _ _ V M) as (_ & _ & _ & _ & Unique & _).
  assert (Table : cx_blocks (rc_cx rc) = block_table (pl_blocks pl) BinNums.Z0 nm_empty).
  { unfold allocated_context in C. destruct (number_func_blocks _ _) as [[[tm cm] ns] count].
    destruct (function_registers _ _ _ _ _) as [rm|]; [|discriminate].
    injection C as <-. exact (proj1 (assigned_labels sy f pl (rev' ns) cm rm true)). }
  destruct (lowered_blocks _ _ _ L) as (payload & reads & _ & Blocks).
  assert (Pairs : map (fun a => (pb_label a,pb_phis a)) (pl_blocks pl) =
    map (fun a => (b_label a,b_phis a)) (fn_blocks f)).
  { clear -Blocks. induction Blocks as [|x y xs ys [Label [Phis _]] _ IH]; [reflexivity|].
    cbn [map]. now rewrite Label,Phis,IH. }
  unfold block_phis. rewrite Table.
  pose proof (block_table_phis (pl_blocks pl) l) as Answer.
  rewrite Pairs in Answer. unfold nm_of_list in Answer. rewrite nm_find_fold_add in Answer.
  rewrite (lookup_rev_unique _ _ l (b_phis b)) in Answer.
  - destruct (nm_find _ _) as [[n ps]|]; exact Answer.
  - now rewrite map_map.
  - apply in_map_iff. exists b. now rewrite Name.
Qed.

(** An ordinary edge emits only the parallel moves. The tag names a
    poll label and has no effect on these lines. *)
Lemma lines md sy f pl rc l b p tag : valid md = Some true -> In (IFunc f) md ->
  Abi.lower_function sy f = Some pl -> allocated_context sy f pl = Some rc ->
  find_block l (fn_blocks f) = Some b ->
  redge_moves rc p (To l) tag = match build_phi_pmoves_acc rc p (b_phis b) [] with
    | Some ms => compile_pmoves ms | None => todo "phi parallel move" end.
Proof.
  intros V M L C Found. unfold redge_moves. cbn [edge_label].
  now rewrite (target _ _ _ _ _ _ _ V M L C Found), app_nil_r.
Qed.

(** Validation checks the set of incoming labels, so it need not rule
    out duplicate pairs. Both the emitter and the interpreter take the
    first pair and validation checks its value. *)
Lemma incoming md f pred b d k pairs : valid md = Some true -> In (IFunc f) md ->
  In pred (fn_blocks f) -> In b (fn_blocks f) -> In (b_label b) (succ_labels (b_jump pred)) ->
  In (Phi d k pairs) (b_phis b) ->
  exists v, pair_value (b_label pred) pairs = Some v /\ lookup (b_label pred) pairs = Some v /\
    valid_use (temp_defs f) k v = true.
Proof.
  intros V M P B Edge PhiIn. pose proof (proj1 (LocatedBindings.block_checks _ _ _ V M B)) as Checks.
  apply forallb_forall with (x:=Phi d k pairs) in Checks; [|exact PhiIn].
  cbn [valid_phi sets_eqb] in Checks. apply andb_true_iff in Checks as [Both Uses].
  apply andb_true_iff in Both as [_ Labels]. apply forallb_forall with (x:=b_label pred) in Labels.
  2: { apply in_map. apply filter_In. split; [exact P|now apply mem_in]. }
  apply mem_in in Labels. clear -Labels Uses. induction pairs as [|[p v] rest IH]; [contradiction|].
  cbn [map fst In] in Labels. cbn [forallb snd] in Uses. apply andb_true_iff in Uses as [Use More].
  cbn [pair_value lookup]. rewrite name_eqb_sym. destruct (name_eqb (b_label pred) p) eqn:Eq.
  - exists v. auto.
  - apply IH; [|exact More]. destruct Labels as [E|H]; [subst p; rewrite term_eqb_refl in Eq; discriminate|exact H].
Qed.
