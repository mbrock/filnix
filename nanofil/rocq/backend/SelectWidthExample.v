(** The callee reads RDX according to its own parameter width. These
    calls distinguish zero extension from sign extension and a narrow
    binding from a full register copy. *)

From Stdlib Require Import List String ZArith Lia.
From Nanofil Require Import Term Syntax Values Memory Semantics ExternalMachine.
From Backend Require Import SelectFootprint Asm Regs Amd64Word Amd64Machine Amd64File Amd64AuditWorld
  Gimso SelectRuntime SelectRep SelectContext SelectPacket SelectImport SelectIndirectWords.
From Backend Require SelectFreeLink SelectGenericWords SelectGate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition target k := mkFunc (TAtom "target") (TAtom "export") RVoid [(k,TAtom "x")]
  [mkBlock (TAtom "start") [] [] JRetVoid].

Definition receives actual formal x y :=
  let args := [Arg actual (Const x)] in let g := target formal in
  let v := push_address (place bank [x] SelectFreeLink.before) 777 in
  let F := Context SelectFreeLink.before (fun _ => False) 777 [] empty_frame
    (plain (fun _ => False)) (fun _ => false) (fun _ => 0) (args_of g) in
  let inner := mkFunctionCall "pizlonatedFIP134_target" g [WInt y] SelectFreeLink.empty v in
  Abi.call_signature CVoid args = Some 134 /\
  (exists need ws res, Abi.public_object g = Some (Plan.FastAndGeneric 134 need ws res)) /\
  get_reg S64 RDX v = x /\ indirect_call_conv g CVoid args [WInt x] = Some (Converted [WInt y] None) /\
  Forall2 (fun p z => word_at_class (fst p) z = Some z) (fn_params g) [WInt y] /\
  packet_at F SelectFreeLink.model inner.

Lemma check_width actual formal x y :
  SelectMixed.mixed SelectGate.rc SelectFreeLink.before SelectFreeLink.before [] (fun _ _ => False)
    [Arg actual (Const x)] [WInt x] [x] ->
  (actual = W \/ actual = L) ->
  same_words [formal] [actual] = true -> wrap S64 x = x ->
  indirect_call_conv (target formal) CVoid [Arg actual (Const x)] [WInt x] = Some (Converted [WInt y] None) ->
  receives actual formal x y.
Proof.
  intros Packed A Kinds Fits Eq.
  assert (Ok : supported [Arg actual (Const x)]) by (constructor; [destruct A as [->| ->]; cbn; auto|constructor]).
  destruct (fast_values _ _ _ _ _ _ _ _ (target formal) CVoid Packed Ok (or_introl eq_refl) (or_introl eq_refl) Kinds)
    as (ys & Conv & Sent). rewrite Eq in Conv. injection Conv as <-.
  unfold receives. cbn zeta.
  assert (B : formal = W \/ formal = L) by (destruct A as [->| ->]; destruct formal; discriminate || auto).
  split; [destruct A as [->| ->]; reflexivity|].
  split; [destruct B as [->| ->]; do 3 eexists; reflexivity|].
  assert (Read : get_reg S64 RDX (push_address (place bank [x] SelectFreeLink.before) 777) = x).
  { change (wrap S64 (wrap S64 x) = x). now rewrite !Fits. }
  split; [exact Read|]. split; [exact Eq|].
  unfold packet_at. cbn [call_machine call_memory call_function call_arguments wire].
  eapply entry_words with (R:=fun _ _ => False) (zs:=[x]); [exact Sent|contradiction|now repeat constructor|].
  destruct B as [->| ->]; (constructor; [exact (f_equal (@Some Z) Read)|constructor]).
Qed.

Example widen : receives W L 4294967295 4294967295.
Proof. apply check_width; try reflexivity; try tauto. apply (SelectMixed.scalar _ _ _ _ _ W true _ 4294967295); [reflexivity|reflexivity|constructor]. Qed.

Example narrow : receives L W 4294967303 7.
Proof. apply check_width; try reflexivity; try tauto. apply (SelectMixed.scalar _ _ _ _ _ L false _ 4294967303); [reflexivity|reflexivity|constructor]. Qed.

(** A supplied tag cannot make the link row accept a different kind. *)
Definition reject actual formal := forall w md rt code (a : addresses rt code) ge n base b tag adapter f block q r src,
  In (IFunc f) md -> In block (fn_blocks f) -> In (RawCall r (Tmp q) [Arg actual src]) (b_insts block) ->
  Abi.call_signature r [Arg actual src] = Some tag -> map fst (fn_params (callee b)) = [formal] ->
  ~ indirect_row w md a ge n base b tag adapter.

Example different_kinds : reject P W /\ reject Single Double.
Proof.
  split; intros w md rt code a ge n base b tag adapter f block q r src Fn Block At Sig Params Row;
    pose proof (object_tag _ _ _ _ _ _ _ _ _ Row) as Tag;
    destruct Row as (_ & _ & _ & _ & _ & fast & generic & _ & _ & Match);
    destruct (Match _ _ _ _ _ Fn Block At ltac:(cbn; lia) Tag Sig) as (_ & _ & _ & _ & Eq);
    rewrite Params in Eq; discriminate.
Qed.
