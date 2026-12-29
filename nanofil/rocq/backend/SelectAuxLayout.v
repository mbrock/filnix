(** The collector numbers arrays by their position in the [[frame]].
    The IR names each local instead. Fusion keeps the declarations in
    order, so the two ways of finding an array agree. *)
From Stdlib Require Import List Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate Dominance.
From Backend Require Import Plan PlanTerm Fuse FrameSlots Abi Layout Regs Amd64StaticUsesLines Amd64Survives Gimso
  SelectLocalPrefix.
From Backend Require Amd64ProofPrefix Amd64Lowering Amd64LocalAccessSource Amd64AllocatedOffsets RegsProof SelectRoots.
Import ListNotations.
Local Open Scope Z_scope.

Definition emitted_locals := flat_map (fun i => match i with
  | FPlain (LocalAlloc x size) => [(x,size)] | _ => [] end).

Lemma fused_locals single ins pr acc code : fused_insts single ins pr acc = Some code ->
  emitted_locals code = emitted_locals (rev acc) ++ declarations ins.
Proof.
  remember (length ins) as fuel. assert (Len : (length ins <= fuel)%nat) by lia.
  clear Heqfuel. revert ins pr acc Len. induction fuel as [|fuel IH]; intros [|i rest] pr acc Len Run.
  1,3: injection Run as <-; unfold rev'; now rewrite <- rev_alt,app_nil_r.
  - inversion Len.
  - rewrite Amd64ProofPrefix.fused_cons in Run.
    destruct (fused_step _ _ _ _) as [[fi take]|] eqn:Step; [|discriminate].
    assert (One : emitted_locals [fi] = declarations [i]).
    { destruct i; try solve [cbn [fused_step reusable fused_inst not_emitted] in Step; injection Step as <- <-; reflexivity];
        destruct fi; try reflexivity; match goal with |- context [FPlain ?j] => destruct j end; try reflexivity;
        apply Amd64Lowering.step_local in Step; discriminate. }
    assert (Keep : declarations (Amd64ProofPrefix.remaining take rest) = declarations rest).
    { destruct take,rest as [|j rest]; try reflexivity. destruct j; try reflexivity.
      now destruct (Amd64LocalAccessSource.cannot_consume _ _ _ _ _ _ _ Step). }
    assert (Eq : emitted_locals code = emitted_locals (rev (fi::acc)) ++ declarations (Amd64ProofPrefix.remaining take rest)).
    { eapply IH; [|exact Run]. destruct take,rest; cbn in *; lia. }
    rewrite Eq,Keep. cbn [rev]. unfold emitted_locals at 1. rewrite flat_map_app. fold (emitted_locals [fi]).
    rewrite One,<- app_assoc. destruct i; reflexivity.
Qed.

Lemma block_locals ps bs blocks : fused_blocks ps bs = Some blocks ->
  flat_map (fun b => emitted_locals (fb_insts b)) blocks = flat_map (fun b => declarations (b_insts b)) bs.
Proof.
  unfold fused_blocks. cbn zeta. generalize (single_proofs ps (map prepared_block bs)).
  intros single. revert blocks. induction bs as [|b bs IH]; intros blocks Run.
  { now injection Run as <-. }
  cbn [map all_some prepared_block b_insts] in Run.
  destruct (fused_insts _ _ _ _) as [code|] eqn:E in Run; [|discriminate].
  destruct (all_some _ _) as [tail|] eqn:T in Run; [|discriminate]. injection Run as <-.
  cbn [flat_map fb_insts]. rewrite (IH _ T),(fused_locals _ _ _ _ _ E). cbn [rev emitted_locals flat_map app].
  f_equal. clear. induction (b_insts b) as [|i rest IH]; [reflexivity|].
  destruct i; try exact IH; try solve [cbn [prepared_insts flat_map app prepared_check declarations]; f_equal; exact IH].
  all: cbn [prepared_insts flat_map app]; unfold prepared_check;
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; exact IH.
Qed.

Lemma suffix_layout sy f pl : lower_function sy f = Some pl ->
  let p := entry_plan f pl in exists pre post,
  fr_roots (pl_frame p) = pre ++ map (fun l => KStackAux (fst l)) (local_objects f) ++ post /\
  Zlength post = Zlength (pl_sites p) /\ Zlength (local_objects f) = pl_nlocals p /\
  forall id, ~ In (KStackAux id) post.
Proof.
  unfold lower_function,Abi.frame_of. intro Plan.
  destruct (fused_blocks _ _) as [bs|] eqn:B; [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] in Plan; [|discriminate].
  destruct (all_some _ _) in Plan; [|discriminate]. destruct (public_object _) in Plan; [|discriminate].
  injection Plan as <-. unfold entry_plan,share_param_lowers.
  pose proof (block_locals _ _ _ B) as Eq. change (flat_map (fun b => emitted_locals (fb_insts b)) bs = local_objects f) in Eq. unfold emitted_locals in Eq.
  destruct (shared_flights f); cbn [pl_frame fr_roots pl_sites pl_nlocals].
  all: rewrite Eq,!app_assoc,<- app_assoc; do 2 eexists; split; [reflexivity|];
    split; [rewrite !Zlength_correct,length_map; reflexivity|]; split; [reflexivity|];
    intros id H; apply in_map_iff in H as [? [Bad _]]; discriminate.
Qed.

Lemma suffix sy f pl id : lower_function sy f = Some pl ->
  let p := entry_plan f pl in let fr := pl_frame p in
  (forall src, ~ In (KStackAux id,src) (fr_aliases fr)) /\
  exists pre post, fr_roots fr = pre ++ post /\ Zlength pre = SelectRoots.count p /\ ~ In (KStackAux id) pre.
Proof.
  unfold lower_function,Abi.frame_of. intro Lower.
  destruct (fused_blocks _ _); [|discriminate]. destruct (signature _ _); [|discriminate].
  destruct (return_protocol _); [|discriminate].
  destruct (temp_storage _ _ _ _) as [[[keys roots] als]|] eqn:Storage in Lower; [|discriminate].
  destruct (all_some _ _) in Lower; [|discriminate]. destruct (public_object _) in Lower; [|discriminate].
  assert (Fresh : ~ In (KStackAux id) roots /\ forall src, ~ In (KStackAux id,src) als).
  { unfold temp_storage in Storage. destruct (setjmp_sites _) in Storage.
    - destruct (temp_slots _ _ _) in Storage; [|discriminate]. injection Storage as <- <- <-. split.
      + intros H. apply in_map_iff in H as [? [Bad _]]. discriminate.
      + intros src H. apply in_flat_map in H as [[m [pool i]] [_ Pair]]. destruct pool; cbn in Pair; intuition discriminate.
    - destruct (_ || _) in Storage; [discriminate|]. injection Storage as <- <- <-. split; [|intros src []].
      intros H. apply in_flat_map in H as [[m k] [_ Pair]]. destruct k; cbn in Pair; intuition discriminate. }
  injection Lower as <-. unfold entry_plan,share_param_lowers,SelectRoots.count. destruct Fresh as [Root Alias].
  destruct (shared_flights f); cbn [pl_frame fr_roots fr_aliases pl_sites pl_nlocals]; split.
  1: exact Alias.
  2: { intros src H. unfold share_aliases in H. apply in_map_iff in H as [[key value] [Same InA]].
       destruct key; cbn [fst] in Same; try discriminate; try (injection Same as -> ->; now apply (Alias src)).
       repeat match type of Same with context [match ?x with _ => _ end] => destruct x; try discriminate end. }
  all: rewrite !app_assoc,<- app_assoc; do 2 eexists; split; [reflexivity|]; split.
  all: try solve [rewrite !Zlength_correct,!length_app,!length_map; lia].
  all: rewrite !in_app_iff; intros [[Bad|Bad]|Bad]; [now elim Root|apply in_flat_map in Bad as [[m k] [_ Pair]]; destruct k; cbn in Pair; intuition discriminate|apply in_map_iff in Bad as [? [Bad _]]; discriminate].
Qed.

Lemma last_declaration md f earlier x n later :
  validated md -> In (IFunc f) md -> local_objects f = earlier ++ (x,n)::later ->
  existsb (fun p => name_eqb x (fst p)) later = false.
Proof.
  unfold validated,valid,valid_items. destruct (existsb _ md); [discriminate|].
  intros V I Objects. injection V as V. apply andb_true_iff in V as [_ V].
  apply forallb_forall with (x:=IFunc f) in V; [|exact I].
  change (valid_func md f = true) in V. unfold valid_func in V.
  destruct (fn_blocks f) as [|b bs]; [discriminate|].
  destruct (Cfg.block_intervals (b::bs)); [|discriminate].
  do 2 apply andb_true_iff in V as [V _]. apply andb_true_iff in V as [_ Locals].
  unfold valid_locals in Locals. do 2 apply andb_true_iff in Locals as [Locals _].
  rewrite Objects,map_app in Locals. clear Objects. induction earlier as [|p earlier IH].
  - cbn [map fst no_dups] in Locals. apply andb_true_iff in Locals as [Absent _].
    apply negb_true_iff in Absent. destruct (existsb _ later) eqn:E; [|reflexivity].
    apply existsb_exists in E as (p & At & Eq). apply name_eqb_true in Eq.
    assert (Validate.mem x (map fst later) = true) by (apply mem_in; rewrite Eq; now apply in_map).
    congruence.
  - apply IH. exact (proj2 (proj1 (andb_true_iff _ _) Locals)).
Qed.
