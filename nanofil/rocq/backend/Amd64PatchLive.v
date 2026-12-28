(** Every numbered instruction of a patch reads the same
    pointer address. We compute the live sets used by the
    allocator and prove that its validator accepts the
    assignment to register R10 at every instruction. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs RegsProof Amd64PatchBlocks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition keep_pointer := Some (zmap_add_nat 0 tt (ZMap.empty unit)).
Definition home_pointer := zmap_add_nat 0 HR10 (ZMap.empty hreg).

Definition pointer_in := zmap_add_nat 0 [0%nat] (ZMap.empty (list nat)).
Definition pointer_out := zmap_add_nat 0 [] (ZMap.empty (list nat)).

(** ## The live set at entry

    Each use puts another zero in the list of generated
    values. The allocator turns this list into an ordered
    set. Its only member has to be zero. *)

Lemma repeated_pointer count : nset_of_list (repeat O (S count)) = [O].
Proof.
  destruct (nset_of_list_spec (repeat O (S count))) as [Sorted Members].
  destruct (nset_of_list _) as [|i rest].
  - assert (Here : In O []) by (apply Members; now left). contradiction.
  - assert (Only : forall t, In t (i :: rest) -> t = O).
    { intros t H. apply Members in H. now apply repeat_spec in H. }
    assert (i = O) by (apply Only; now left). subst i.
    destruct rest as [|j rest]; [reflexivity|].
    assert (j = O) by (apply Only; right; now left).
    cbn [pts_wf] in Sorted. lia.
Qed.

Lemma generate_pointer count gen :
  gk_insts_step keep_pointer (repeat use_pointer count) (ZMap.empty unit) gen [] =
    (ZMap.empty unit, repeat O count ++ gen, []).
Proof.
  revert gen. induction count as [|count IH]; intro gen; [reflexivity|].
  change (gk_insts_step keep_pointer (repeat use_pointer count)
    (ZMap.empty unit) (0%nat :: gen) [] =
    (ZMap.empty unit, repeat O (S count) ++ gen, [])).
  rewrite IH. cbn [repeat]. rewrite (repeat_cons count O), <- app_assoc. reflexivity.
Qed.

Lemma pointer_gen_kill count :
  rblock_gen_kill keep_pointer (mkRBlock 0 [] [] (repeat use_pointer (S count)) []) =
  ([O], []).
Proof.
  unfold rblock_gen_kill. cbn [rb_phis rb_insts rblock_phi_defs_acc gk_defs_step].
  rewrite (eq_refl : nset_of_list [] = []). cbn [gk_defs_step].
  rewrite generate_pointer, app_nil_r. cbn [rb_jump_uses filter_keep_acc].
  change ((nset_of_list (repeat O (S count)), @nil nat) = ([O], @nil nat)).
  now rewrite repeated_pointer.
Qed.

Lemma pointer_liveness count :
  rblock_liveness keep_pointer (use_blocks (S count)) =
    Some (pointer_in,pointer_out,pointer_out).
Proof.
  unfold rblock_liveness. cbn [use_blocks build_gk_map].
  rewrite pointer_gen_kill. reflexivity.
Qed.

(** ## The reverse scan

    The last store reads the pointer and makes it live.
    Every preceding store keeps it live. The validator
    thus sees just one occupied register at each step. *)

Lemma pointer_reverse count :
  check_rinsts_rev home_pointer keep_pointer (repeat use_pointer (S count)) [] =
    Some [O].
Proof.
  assert (Keeps : forall k,
    check_rinsts_rev home_pointer keep_pointer (repeat use_pointer k) [O] = Some [O]).
  { induction k; [reflexivity|assumption]. }
  apply Keeps.
Qed.

Theorem pointer_valid count :
  valid_alloc patch_cm [O] (use_blocks (S count)) home_pointer = true.
Proof.
  unfold valid_alloc.
  change (ZMap.elements home_pointer) with [(0,HR10)].
  cbn [classes_eligible rm_domain_acc].
  change (Some (ZMap.add 0 tt (ZMap.empty unit))) with keep_pointer.
  rewrite pointer_liveness.
  cbn [use_blocks check_rblocks rb_insts].

  match goal with
  | |- context[check_rinsts_rev _ _ _ ?finish] => change finish with (@nil nat)
  end.
  unfold rev'. rewrite <- rev_alt, rev_repeat, pointer_reverse. reflexivity.
Qed.

Lemma use_blocks_wf count : rblocks_wf (use_blocks count).
Proof. repeat constructor. Qed.

(** ## What the allocation theorem gives us

    We instantiate the existing allocation theorem with
    this numbered block. The pointer starts in R10.
    Every operand read in the allocator's abstract trace
    then agrees with the unallocated one, for any slot map. *)

Lemma use_slots slots count :
  insts_slot_ok home_pointer slots (repeat use_pointer count) [].
Proof.
  induction count; [exact I|]. split; [intros d t []|assumption].
Qed.

Lemma use_needs count :
  insts_need (repeat use_pointer count) [] = repeat O count.
Proof. induction count; [reflexivity|]. cbn [repeat insts_need]. now rewrite IHcount. Qed.

Theorem pointer_reads_agree count slots trace values ms :
  insts_exec_wf (repeat use_pointer (S count)) trace ->
  ms_reg ms HR10 = values O ->
  insts_reads_agree home_pointer slots (repeat use_pointer (S count)) trace values ms.
Proof.
  intros Run Entry.
  pose proof (valid_alloc_sound patch_cm [O] (use_blocks (S count)) home_pointer
    slots [] trace (use_blocks_wf _) (pointer_valid count) Run (use_slots slots _)) as Sound.
  assert (Inputs : forall t, In t (cfg_trace_need (use_blocks (S count)) O []) -> In t [O]).
  { intros t Need. change (In t (insts_need (repeat use_pointer (S count)) [])) in Need.
    rewrite use_needs in Need. apply repeat_spec in Need. subst t. now left. }
  destruct (Sound (fun t _ => Inputs t)) as (_ & _ & Agree).
  assert (Initial : state_agrees home_pointer slots [O] values ms).
  { intros t [<-|[]]. exact Entry. }
  exact (proj1 (Agree values ms Initial)).
Qed.
