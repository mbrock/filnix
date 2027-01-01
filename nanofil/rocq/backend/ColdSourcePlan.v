(** The loader has already checked that the compiler emitted the file.
    It need not lower the function bodies again to find their [[getter]]
    calls. Only a pointer copy from a global can introduce such a call
    in a body. Aliases and [[thunk|thunks]] keep their own rules. *)
From Stdlib Require Import List String ZArith.
From Stdlib Require Fin.
From Nanofil Require Import Term Maps Syntax.
From Backend Require Import Plan Abi Fuse Regs EmitData Amd64Compiled Amd64Survives
  Amd64EmitAllocation SelectCrossEdge.
From Backend Require ColdPlan ColdScan DirectProvider Gimso SelectLayout LocatedAbi LocatedBranch.
Import ListNotations.
Local Open Scope list_scope.

Definition copy sy i := match i with
  | Let d P Copy [Global n] => ColdPlan.action_names (AGetter (getter_target sy n) d)
  | _ => [] end.
Definition item_names sy it := match it with
  | IFunc f => flat_map (fun b => flat_map (copy sy) (b_insts b)) (fn_blocks f)
  | IAlias _ _ target => if alias_target_local sy target then [] else [DirectProvider.sym_of target]
  | _ => [] end.
Definition inventory md := let sy := module_symbols md in
  flat_map (item_names sy) md ++ match lower_thunks sy md with
  | Some ts => flat_map ColdPlan.thunk_names ts
  | None => [] end.
Definition calls md n := existsb (String.eqb (DirectProvider.sym_of n)) (inventory md).

(** ## Following copies through lowering

    The compiler drops source locations and can combine a [[check]]
    with the access after it. Neither instruction in that pair can
    supply a global address. A copy therefore occupies its own slot. *)
Local Lemma prepared sy ins : flat_map (copy sy) (prepared_insts ins) = flat_map (copy sy) ins.
Proof.
  induction ins as [|i ins IH]; [reflexivity|]. unfold prepared_insts in *.
  cbn [flat_map]. rewrite flat_map_app,IH. f_equal.
  destruct i; try reflexivity. cbn [prepared_check flat_map].
  repeat match goal with |- context [match ?x with _ => _ end] => is_var x; destruct x; try reflexivity end.
  apply app_nil_r.
Qed.

Local Definition fused_names sy fi := match fi with FPlain i => copy sy i | _ => [] end.
Local Lemma access sy st i q p a : proven_access st i q p = Some a -> copy sy i = [].
Proof.
  destruct i as [d k o xs| | | | | | | | | |]; try reflexivity.
  destruct k; try reflexivity. destruct o; try reflexivity. discriminate.
Qed.
Local Lemma chunk sy xs fi : SelectLayout.fusion xs fi -> flat_map (copy sy) xs = fused_names sy fi.
Proof.
  intros [single pr i rest chosen take Step]. unfold fused_step in Step.
  match type of Step with (match ?found with _ => _ end) = _ => destruct found as [[[q off] p]|] end.
  - destruct (_ && _)%bool; [|discriminate]. destruct (proven_access _ _ _ _) eqn:A; [|discriminate].
    injection Step as <- <-. cbn [flat_map]. now rewrite (access sy _ _ _ _ _ A).
  - unfold fused_inst in Step.
    repeat match type of Step with
    | (match proven_access ?st ?j ?q ?p with _ => _ end) = _ =>
        destruct (proven_access st j q p) eqn:A
    | (match ?v with _ => _ end) = _ => destruct v
    end; try discriminate; injection Step as <- <-; cbn [flat_map firstn fused_names];
      try now rewrite app_nil_r.
    all: try reflexivity; now rewrite (access sy _ _ _ _ _ A).
Qed.

Local Definition planned p := match p with PAbi acts => flat_map ColdPlan.action_names acts | _ => [] end.
Local Lemma lowered sy payload reads fi p : lower_inst sy payload reads fi = Some p ->
  fused_names sy fi = planned p.
Proof.
  unfold lower_inst. intro H.
  repeat match type of H with
  | (match ?v with _ => _ end) = _ => destruct v
  end; try discriminate; injection H as <-; try reflexivity.
  - cbn [planned flat_map ColdPlan.action_names app]. now rewrite app_nil_r.
  - destruct (small_copy _ _ _ _) eqn:F; [|reflexivity].
    destruct (LocatedAbi.copy_filter _ _ _ _ _ F) as (? & ? & ? & ->). reflexivity.
Qed.

Local Lemma chunks sy payload reads xs fis pis : SelectLayout.covers SelectLayout.fusion xs fis ->
  all_some (lower_inst sy payload reads) fis = Some pis -> flat_map (copy sy) xs = flat_map planned pis.
Proof.
  intro C. revert pis. induction C as [|ys fi rest fs F C IH]; intros pis H.
  - now injection H as <-.
  - cbn [all_some] in H. destruct (lower_inst _ _ _ _) eqn:L; [|discriminate].
    destruct (all_some _ fs) eqn:Tail; [|discriminate]. injection H as <-.
    now rewrite flat_map_app,(chunk _ _ _ F),(lowered _ _ _ _ _ L),(IH _ eq_refl).
Qed.

(** ## Following calls through instruction selection

    The selector can fold a [[flight]] into an access or a comparison
    into a branch. Both transformations leave the ABI actions in place,
    regardless of the read counts that guide the selector. *)
Local Lemma pair reads i p j q e : try_fuse_flight reads i p j q = Some e ->
  planned p ++ planned q = ColdPlan.instruction_names e.
Proof.
  unfold try_fuse_flight. intro H.
  repeat match type of H with (match ?x with _ => _ end) = _ => destruct x end;
    try discriminate; injection H as <-; reflexivity.
Qed.
Local Lemma selected reads ps i acc :
  flat_map ColdPlan.instruction_names (rev (build_einsts_rev reads i ps acc)) =
  flat_map ColdPlan.instruction_names (rev acc) ++ flat_map planned ps.
Proof.
  revert ps i acc. fix IH 1. intros [|p tail] i acc.
  - now rewrite app_nil_r.
  - pose proof (IH tail (i+1)%Z (EPlain i p :: acc)) as Keep.
    destruct tail as [|q rest].
    + cbn [build_einsts_rev rev flat_map]. rewrite flat_map_app. destruct p; reflexivity.
    + cbn [build_einsts_rev]. destruct (try_fuse_flight _ _ _ _ _) eqn:F.
      * rewrite IH. cbn [rev flat_map]. rewrite flat_map_app. cbn [flat_map].
        now rewrite app_nil_r,<- (pair _ _ _ _ _ _ F),!app_assoc.
      * etransitivity; [exact Keep|]. cbn [rev flat_map]. rewrite flat_map_app. cbn [flat_map].
        rewrite app_nil_r,<- app_assoc. destruct p; reflexivity.
Qed.
Local Lemma block reads b : ColdPlan.block_names (build_eblock reads b) = flat_map planned (pb_insts b).
Proof.
  pose proof (selected reads (pb_insts b) 0%Z []) as E.
  pose proof (LocatedBranch.branch_choice reads b) as Branch.
  unfold ColdPlan.block_names. rewrite <- (rev_involutive (eb_insts _)).
  revert E. destruct Branch; cbn [rev]; rewrite ?flat_map_app;
    cbn [flat_map ColdPlan.instruction_names]; rewrite ?app_nil_r; auto.
Qed.

Local Lemma body sy f pl : lower_function sy f = Some pl ->
  item_names sy (IFunc f) = flat_map ColdPlan.block_names (allocated_blocks pl).
Proof.
  intro Lower. destruct (lowered_blocks _ _ _ Lower) as (payload & reads & _ & Blocks).
  rewrite allocated_blocks_map. generalize (plan_read_counts_acc (pl_blocks pl) nm_empty) as counts.
  intro counts. cbn [item_names]. induction Blocks as [|b pb bs pbs B _ IH]; [reflexivity|].
  destruct B as (_ & _ & _ & fis & Fused & P).
  destruct (SelectLayout.fusion_chunks _ _ _ _ _ Fused) as (code & -> & Cover).
  cbn [flat_map map]. rewrite IH,block,<- prepared. now rewrite (chunks _ _ _ _ _ _ Cover P).
Qed.

(** Successful emission gives every function a plan. Nothing here
    depends on which provider the linker selects for a symbol. *)
Theorem inventory_exact md outputs : force_pieces (module_code_allocated md) = Some outputs ->
  inventory md = ColdPlan.inventory md.
Proof.
  intro Built. unfold inventory,ColdPlan.inventory. cbn zeta. f_equal.
  rewrite !flat_map_concat_map. f_equal. apply map_ext_in. intros [f| | |] Member; try reflexivity.
  apply In_nth_error in Member as [index At].
  destruct (emitted_function_piece _ _ _ _ Built At) as (pl & code & Lower & _).
  cbn [ColdPlan.item_names]. rewrite Lower. now apply body.
Qed.

Theorem calls_exact {count} (raw : Fin.t count -> file) V providers i n :
  Gimso.compiles_to_amd64 (program (raw i)) (code (raw i)) ->
  calls (program (raw i)) n = ColdScan.calls raw V providers i n.
Proof.
  intro Built. rewrite <- (ColdPlan.calls_exact _ _ _ _ _ Built).
  destruct Built as (os & Emit & _). unfold calls,ColdPlan.calls. now rewrite (inventory_exact _ _ Emit).
Qed.
