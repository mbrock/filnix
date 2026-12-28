(** Once the optimizer redirects all the stores, the
    argument is the only input to the numbered block.
    The addition still writes the derived address. We
    show that the allocator may keep the argument in R10
    and write that result to R11 without disturbing any
    subsequent read. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64MovesLive Amd64OverlayBlocks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Lemma over_gen count gen :
  let defs := zmap_add_nat 2 tt (ZMap.empty unit) in
  gk_insts_step keep_moves (repeat use_pointer count) defs gen [2] =
    (defs,repeat 0 count ++ gen,[2]).
Proof.
  intro defs. revert gen. induction count as [|count IH]; intro gen; [reflexivity|].
  change (gk_insts_step keep_moves (repeat use_pointer count) defs (0 :: gen) [2] =
    (defs, repeat 0 (S count) ++ gen,[2])).
  rewrite IH. cbn [repeat]. rewrite (repeat_cons count O), <- app_assoc. reflexivity.
Qed.

Definition over_operands count := use_pointer :: derive_pointer :: repeat use_pointer count.

Lemma over_gen_kill count :
  rblock_gen_kill keep_moves (mkRBlock 0 [] [] (over_operands count) []) = ([0],[2]).
Proof.
  change ((let '(_,g,k) :=
    gk_insts_step keep_moves (repeat use_pointer count)
      (zmap_add_nat 2 tt (ZMap.empty unit)) [0;0;0] [2] in
    (nset_of_list g,nset_of_list k)) = ([0],[2])).
  rewrite over_gen. cbn beta iota zeta.
  change ([0;0;0]) with (repeat O 3). rewrite <- repeat_app.
  replace (count+3)%nat with (S (count+2)) by lia.
  now rewrite repeated_pointer.
Qed.

Lemma over_liveness count :
  rblock_liveness keep_moves (over_rblocks count) =
    Some (pointer_in,pointer_out,pointer_out).
Proof.
  unfold rblock_liveness. cbn [over_rblocks build_gk_map].
  fold (over_operands count). rewrite over_gen_kill. reflexivity.
Qed.

Lemma over_reverse count live :
  live = [] \/ live = [0] ->
  check_rinsts_rev move_homes keep_moves
    (repeat use_pointer count ++ [derive_pointer;use_pointer]) live = Some [0].
Proof.
  revert live. induction count as [|count IH]; intros live [->| ->]; try reflexivity.
  all: apply (IH [0]); now right.
Qed.

Theorem over_allocation_valid count :
  valid_alloc over_cm [0] (over_rblocks count) move_homes = true.
Proof.
  unfold valid_alloc.
  change (ZMap.elements move_homes) with ([(0%Z,HR10);(2%Z,HR11)]).
  cbn [classes_eligible rm_domain_acc].
  change (Some (ZMap.add 2%Z tt (ZMap.add 0%Z tt (ZMap.empty unit)))) with keep_moves.
  rewrite over_liveness.
  cbn [over_rblocks check_rblocks rb_insts].
  match goal with
  | |- context[check_rinsts_rev _ _ _ ?finish] => change finish with (@nil nat)
  end.
  unfold rev'. rewrite <- rev_alt. cbn [rev].
  rewrite rev_repeat, <- app_assoc, over_reverse by now left. reflexivity.
Qed.


(** ## Operand agreement

    The validation result lets us use the register
    allocation soundness theorem. Its abstract execution
    can supply any values for the results. Only the
    argument's initial value matters for the reads. *)

Theorem over_reads_agree count slots trace values mach :
  insts_exec_wf (over_operands count) trace ->
  ms_reg mach HR10 = values 0 ->
  insts_reads_agree move_homes slots (over_operands count) trace values mach.
Proof.
  intros Run Entry.
  assert (Wf : rblocks_wf (over_rblocks count)) by repeat constructor.
  assert (Slots : insts_slot_ok move_homes slots (over_operands count) []).
  { split; [intros x y []|]. split.
    - intros x y [<-|[]] _ _ Unmapped. discriminate.
    - clear Run Wf. induction count; [exact I|].
      split; [intros x y []|assumption]. }
  pose proof (valid_alloc_sound over_cm [0] _ move_homes slots [] trace Wf
    (over_allocation_valid count) Run Slots) as Sound.
  assert (Inputs : forall t, In t (cfg_trace_need (over_rblocks count) 0 []) -> In t [0]).
  { intros t Need. change (In t (insts_need (over_operands count) [])) in Need.
    cbn [over_operands insts_need use_pointer derive_pointer ri_defs ri_uses app] in Need.
    destruct Need as [<-|[<-|[<-|Tail]]]; try now left.
    apply live_without_list_in in Tail as [Tail _].
    rewrite use_needs in Tail. apply repeat_spec in Tail. now left. }
  destruct (Sound (fun t _ => Inputs t)) as (_ & _ & Agree).
  assert (Initial : state_agrees move_homes slots [0] values mach).
  { intros t [<-|[]]. exact Entry. }
  exact (proj1 (Agree values mach Initial)).
Qed.
