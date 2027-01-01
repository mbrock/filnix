(** The allocator expects operands to be constants or temporaries.
    A direct call can name its function, and a pointer copy can name
    a global. Validation enforces these restrictions except for calls
    through a temporary. We rule those out by following each source
    block through the compiler's fusion pass. *)
From Stdlib Require Import List Bool.
From Nanofil Require Import Term Syntax Validate.
From Backend Require Import Plan Fuse Abi LocatedAllocation.
From Backend Require Gimso LocatedBindings Amd64Compiled Amd64ProofPrefix Amd64Lowering.
Import ListNotations.

(** Fusion can take the instruction after a function check only when
    that instruction is a raw call. A checked call cannot disappear
    into the preceding instruction. *)
Lemma next single pr i r n args tail fi :
  fused_step single pr i (Call r (Tmp n) args :: tail) <> Some (fi,true).
Proof.
  unfold fused_step. intro E.
  match type of E with (match ?found with _ => _ end) = _ => destruct found as [[[q off] p]|] end.
  - destruct (_ && _) in E; [|discriminate]. destruct (proven_access _ _ _ _) in E; discriminate.
  - unfold fused_inst in E. cbn [proven_access] in E.
    repeat match type of E with
    | (match ?v with _ => _ end) = _ => destruct v
    | (if ?v then _ else _) = _ => destruct v
    end; discriminate.
Qed.

Lemma fused single xs pr acc code r n args : fused_insts single xs pr acc = Some code ->
  ~ In (Call r (Tmp n) args) xs.
Proof.
  revert xs pr acc. fix IH 1. intros [|i rest] pr acc Run Member; [contradiction|].
  rewrite Amd64ProofPrefix.fused_cons in Run.
  destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step; [|discriminate].
  destruct Member as [->|Member]; [discriminate Step|].
  destruct take; [|exact (IH rest _ _ Run Member)].
  destruct rest as [|j tail]; [contradiction|].
  destruct Member as [->|Member]; [eapply next; exact Step|exact (IH tail _ _ Run Member)].
Qed.

Lemma operand cs k v : valid_use cs k v = true -> plain_value v = true.
Proof. destruct v; easy. Qed.

(** The length check matters because [combine] drops any extra operands. *)
Lemma operands cs ks vs : Nat.eqb (length ks) (length vs) &&
  forallb (fun kv => valid_use cs (fst kv) (snd kv)) (combine ks vs) = true ->
  forallb plain_value vs = true.
Proof.
  revert vs. induction ks as [|k ks IH]; intros [|v vs] H; try reflexivity; try discriminate.
  cbn [length Nat.eqb combine forallb fst snd] in H. apply andb_prop in H as [Len Uses].
  apply andb_prop in Uses as [V Rest]. apply andb_true_iff. split; [eapply operand; exact V|].
  apply IH. now apply andb_true_iff.
Qed.

Lemma operation cs o k vs :
  match op_arg_classes o k with
  | Some ks => Nat.eqb (length ks) (length vs) &&
      forallb (fun kv => valid_use cs (fst kv) (snd kv)) (combine ks vs)
  | None => false end = true -> forallb plain_value vs = true.
Proof. destruct (op_arg_classes o k); [apply operands|discriminate]. Qed.

Lemma arguments cs args : forallb (fun a => valid_use cs (arg_class a) (arg_value a)) args = true ->
  forallb (fun a => plain_value (arg_value a)) args = true.
Proof.
  rewrite !forallb_forall. intros H a I. eapply operand. exact (H a I).
Qed.

Lemma instruction md cs i : valid_inst md cs i = true ->
  (forall r n args, i <> Call r (Tmp n) args) -> plain_inst i = true.
Proof.
  intros V No. destruct i as [d k o vs|d o args lw|w off v a|off v a es|r callee args|r callee args| | | | |m ins outs];
    cbn [valid_inst] in V; cbn [plain_inst]; try reflexivity.
  - rewrite andb_true_r. apply orb_true_iff.
    pose proof (operation cs o k vs) as Check.
    destruct k; try solve [left; apply Check; exact (proj2 (andb_prop _ _ V))].
    destruct o; try solve [left; apply Check; exact (proj2 (andb_prop _ _ V))].
    destruct vs as [|[t|z|g] [|v vs]]; try solve [left; reflexivity|right; reflexivity].
    all: left; apply Check; exact (proj2 (andb_prop _ _ V)).
  - apply andb_prop in V as [V Low]. apply andb_prop in V as [_ Uses]. apply andb_true_iff. split.
    + rewrite forallb_forall in *. intros v I. apply in_map_iff in I as (arg & <- & I).
      specialize (Uses arg I). destruct arg; eapply operand; exact Uses.
    + destruct lw; [reflexivity|eapply operand; exact Low].
  - destruct (width_value_ok w); [|discriminate]. apply andb_prop in V as [X Y].
    apply andb_true_iff. split; eapply operand; eassumption.
  - apply andb_prop in V as [V Y]. apply andb_prop in V as [_ X].
    apply andb_true_iff. split; eapply operand; eassumption.
  - destruct callee; [exfalso; eapply No; reflexivity|discriminate|].
    apply andb_prop in V as [_ Uses]. eapply arguments; exact Uses.
  - apply andb_prop in V as [C Uses]. apply andb_true_iff. split.
    + eapply operand; exact C.
    + eapply arguments; exact Uses.
  - unfold valid_fixed in V. destruct (fixed_regs m). apply andb_prop in V as [_ Uses].
    rewrite forallb_forall in *. intros v I. apply in_map_iff in I as (rv & <- & I).
    specialize (Uses rv I). apply andb_prop in Uses as [U _]. eapply operand; exact U.
Qed.

Lemma jump f cs j : valid_jump f cs j = true -> plain_jump j = true.
Proof.
  destruct j; cbn [valid_jump plain_jump]; try easy.
  - intros V. apply andb_prop in V as [V _]. apply andb_prop in V as [U _]. eapply operand; exact U.
  - destruct (fn_ret f); try discriminate; apply operand.
  - destruct (fn_ret f); try discriminate; apply operands.
Qed.

(** Successful compilation gives a fusion result for each block, even
    when no execution ever reaches the block. *)
Theorem compiled md code : Gimso.validated md -> Gimso.compiles_to_amd64 md code -> plain_module md.
Proof.
  intros V (os & Built & _) f M. destruct (In_nth_error _ _ M) as [idx At].
  destruct (Amd64Compiled.emitted_function_piece _ _ _ _ Built At) as (pl & lines & Low & _).
  unfold lower_function in Low. destruct (fused_blocks _ _) as [bs|] eqn:Fused; [|discriminate].
  unfold plain_function. apply forallb_forall. intros b B.
  destruct (LocatedBindings.block_checks _ _ _ V M B) as (Phis & Insts & Jump).
  unfold plain_block. rewrite !andb_true_iff. split; [split|now apply (jump _ _ _ Jump)].
  - rewrite forallb_forall in Phis |- *. intros [d k pairs] I. specialize (Phis _ I).
    apply andb_prop in Phis as [_ Uses]. rewrite forallb_forall in Uses |- *.
    intros p P. eapply operand; exact (Uses p P).
  - unfold fused_blocks in Fused.
    destruct (Amd64Lowering.all_some_in _ _ _ (prepared_block b) Fused (in_map _ _ _ B)) as [fb [Step _]].
    cbn [prepared_block b_insts] in Step.
    destruct (fused_insts _ _ _ _) as [out|] eqn:Run in Step; [|discriminate].
    rewrite forallb_forall in Insts |- *. intros i I. apply (instruction _ _ _ (Insts i I)).
    intros r n args E. subst i. eapply (fused _ _ _ _ _ r n args Run).
    apply in_flat_map. exists (Call r (Tmp n) args). split; [exact I|now left].
Qed.
