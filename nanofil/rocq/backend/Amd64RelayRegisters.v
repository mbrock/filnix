(** We prove that the relay's register assignment
    passes the allocator's validator. The argument
    works for every candidate order that the
    weights can produce. It also covers [[live|live]]
    values along paths that go around the loop
    any number of times. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64MovesLive Amd64CopyBlocks Amd64EmitSort Amd64EmitRegisters
  Amd64CopyRegisters Amd64Overlay Amd64RelayReads Amd64RelayBlocks Amd64RelayWeights.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition relay_register i :=
  match i with
  | 0 => HRbx
  | 1 | 2 => HR12
  | 5 => HR11
  | _ => HR10
  end.

Definition relay_homes pr :=
  fold_left (fun rm i => zmap_add_nat i (relay_register i) rm)
    (relay_order pr) (ZMap.empty hreg).

Definition relay_domain :=
  rm_domain_acc (ZMap.elements (relay_homes NoExtra)) (ZMap.empty unit).

Definition relay_keep (pr : relay_priority) (allocating : bool) :=
  if allocating then Some (relay_targets pr) else Some relay_domain.

Definition relay_defs :=
  zmap_add_nat 5 tt (zmap_add_nat 4 tt (zmap_add_nat 2 tt (ZMap.empty unit))).

(** A store reads its value and, for the derived
    address, its pointer from earlier definitions in
    the block. The only possible new use from outside
    the block is another read of the source pointer. *)
Lemma relay_generation pr allocating ws gen :
  In 0 gen -> Forall (eq 0) gen ->
  (let '(d,g,k) := gk_insts_step (relay_keep pr allocating)
    (map relay_operand ws ++ [relay_decrement]) relay_defs gen [5;4;2] in
    (nset_of_list (gk_uses_step [7] d g),nset_of_list k)) = ([0],[2;4;5;7]).
Proof.
  revert gen. induction ws as [|[] ws IH]; intros gen Seen Only.
  - destruct allocating, pr.
    all: change ((nset_of_list gen, [2;4;5;7]) = ([0],[2;4;5;7])).
    all: now rewrite (same_points _ _ Seen Only).
  - destruct allocating, pr; exact (IH (0 :: gen) ltac:(now left) ltac:(now constructor)).
  - destruct allocating, pr; exact (IH _ Seen Only).
Qed.

Lemma relay_gk pr allocating ws bi succs :
  rblock_gen_kill (relay_keep pr allocating)
    (mkRBlock bi succs [(2,[(0,Some 1);(1,Some 7)])] (relay_operands ws) [7]) =
    ([0],[2;4;5;7]).
Proof.
  pose proof (relay_generation pr allocating ws [0;0;0] ltac:(now left)
    ltac:(repeat constructor)) as H.
  destruct allocating, pr; exact H.
Qed.

Definition relay_out :=
  zmap_add_nat 2 [] (zmap_add_nat 1 [0;7] (zmap_add_nat 0 [0;1] (ZMap.empty (list nat)))).

Lemma relay_live_sets pr allocating ws :
  rblock_liveness (relay_keep pr allocating) (relay_rblocks ws) =
    Some (copy_in,relay_out,copy_across).
Proof.
  unfold rblock_liveness. cbn [relay_rblocks build_gk_map].
  rewrite relay_gk. destruct allocating, pr; reflexivity.
Qed.


(** ## The reverse scan

    A later store may need both the loaded word
    and the sum. The loop's first store always
    needs both. The addition and load then account
    for both definitions before the [[phi]]. *)

Definition relay_prefix :=
  [relay_operand Derived;mkRInst [0;0] [5] RCallNone;mkRInst [0] [4] RCallNone].

Lemma relay_reverse pr ws live :
  live = [0;2] \/ live = [0;2;4] \/ live = [0;2;4;5] ->
  check_rinsts_rev (relay_homes pr) (relay_keep pr false)
    (map relay_operand ws ++ relay_prefix) live = Some [0;2].
Proof.
  revert live. induction ws as [|[] ws IH]; intros live [->|[->| ->]]; destruct pr.
  all: try reflexivity.
  all: first [exact (IH [0;2;4] (or_intror (or_introl eq_refl))) |
              exact (IH [0;2;4;5] (or_intror (or_intror eq_refl)))].
Qed.

Theorem relay_alloc_valid pr ws :
  valid_alloc relay_cm [0;1] (relay_rblocks ws) (relay_homes pr) = true.
Proof.
  unfold valid_alloc.
  assert (Homes : ZMap.elements (relay_homes pr) =
    [(0%Z,HRbx);(1%Z,HR12);(2%Z,HR12);(4%Z,HR10);(5%Z,HR11);(7%Z,HR10)])
    by (destruct pr; reflexivity).
  rewrite Homes. cbn [classes_eligible].
  change (Some (rm_domain_acc _ _)) with (relay_keep pr false).
  rewrite relay_live_sets.
  assert (Reverse : check_rinsts_rev (relay_homes pr) (relay_keep pr false)
    (rev' (relay_operands ws)) [0;7] = Some [0;2]).
  { unfold rev', relay_operands. rewrite <- rev_alt. cbn [rev]. rewrite rev_app_distr.
    cbn [map rev app]. rewrite <- !app_assoc, <- map_rev.
    destruct pr; apply (relay_reverse _ (rev ws) [0;2]); now left. }
  cbn [relay_rblocks check_rblocks rb_insts].
  match goal with
  | |- context[check_rinsts_rev _ _ (rev' (relay_operands _)) ?finish] =>
      change finish with ([0;7])
  end.
  rewrite Reverse. destruct pr; reflexivity.
Qed.

(** The word and the derived address are live
    together at the store. Giving them the same
    register fails even without any extra stores. *)
Example shared_destination :
  valid_alloc relay_cm [0;1] (relay_rblocks [])
    (zmap_add_nat 5 HR10 (relay_homes NoExtra)) = false.
Proof. reflexivity. Qed.


(** ## Register agreement across calls

    The earlier allocation proof tracks the
    values read at each instruction on a trace.
    Once we account for all uses, it works with
    any choice of stack slots. *)

Lemma relay_assigned pr ws :
  Forall (block_assigned (relay_homes pr)) (relay_rblocks ws).
Proof.
  assert (Body : Forall (in_registers (relay_homes pr)) (relay_operands ws)).
  { unfold relay_operands.
    constructor; [intros t [<-|[<-|[]]]; destruct pr; discriminate|].
    constructor; [intros t [<-|[<-|[<-|[]]]]; destruct pr; discriminate|].
    constructor; [intros t [<-|[<-|[]]]; destruct pr; discriminate|].
    apply Forall_app. split.
    - induction ws as [|[] ws IH]; [constructor| |].
      all: constructor; [|exact IH]; intros t [<-|[<-|[]]]; destruct pr; discriminate.
    - constructor; [|constructor]. intros t [<-|[<-|[]]]; destruct pr; discriminate. }
  constructor.
  - split; [constructor|]. split; [intros t []|]. split; [intros t []|intros pred t []].
  - constructor.
    + split; [exact Body|]. split; [intros t [<-|[]]; destruct pr; discriminate|].
      split; [intros t [<-|[]]; destruct pr; discriminate|].
      intros [|[|pred]] t; [| |intros []].
      all: intros [<-|[]]; destruct pr; discriminate.
    + constructor; [|constructor]. split; [constructor|].
      split; [intros t []|]. split; [intros t []|intros pred t []].
Qed.

Theorem relay_reads_agree pr ws slots tr exit_ies values mach :
  let blocks := relay_rblocks ws in
  cfg_trace_valid blocks 0 tr exit_ies ->
  state_agrees (relay_homes pr) slots [0;1] values mach ->
  @cfg_trace_agrees Z (relay_homes pr) slots blocks 0 tr exit_ies values mach.
Proof.
  apply (cfg_register_reads_agree relay_cm [0;1]).
  - repeat constructor.
  - apply relay_alloc_valid.
  - apply relay_assigned.
Qed.
