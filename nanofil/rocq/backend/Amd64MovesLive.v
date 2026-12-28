(** The allocator's liveness pass sees a single input.
    Loads define the word and stores consume it. A store
    therefore needs two distinct registers even though
    only the pointer is live at entry. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Local Open Scope nat_scope.

Definition keep_moves := Some (zmap_add_nat 2 tt (zmap_add_nat 0 tt (ZMap.empty unit))).
Definition move_homes := zmap_add_nat 2 HR11 home_pointer.

Lemma same_points k xs :
  In k xs -> Forall (eq k) xs -> nset_of_list xs = [k].
Proof.
  intros Here Only. rewrite Forall_forall in Only.
  destruct (nset_of_list_spec xs) as [Sorted Members].
  destruct (nset_of_list xs) as [|i rest].
  - assert (In k []) by (now apply Members). contradiction.
  - assert (k = i) by (apply Only, Members; now left). subst i.
    destruct rest as [|j rest]; [reflexivity|].
    assert (k = j) by (apply Only, Members; right; now left).
    cbn [pts_wf] in Sorted. lia.
Qed.

Definition generated gen kill : Prop :=
  In 0 gen /\ Forall (eq 0) gen /\ In 2 kill /\ Forall (eq 2) kill.

Lemma move_generation ms defs gen kill :
  zmap_find_nat 0 defs = None ->
  zmap_find_nat 2 defs = Some tt ->
  generated gen kill ->
  let '(_,g,k) := gk_insts_step keep_moves (map move_operand ms) defs gen kill in
  generated g k.
Proof.
  revert defs gen kill. induction ms as [|[[] z] ms IH]; intros defs gen kill P0 Y Good.
  - exact Good.
  - change (let '(_,g,k) := gk_insts_step keep_moves (map move_operand ms)
        (zmap_add_nat 2 tt defs) (gk_uses_step [0] defs gen) (2 :: kill) in generated g k).
    cbn [gk_uses_step]. rewrite P0. apply IH.
    + unfold zmap_find_nat, zmap_add_nat. rewrite ZF.add_neq_o by discriminate. exact P0.
    + unfold zmap_find_nat, zmap_add_nat. now rewrite ZF.add_eq_o by reflexivity.
    + destruct Good as (_ & G & _ & K). repeat split; [now left|now constructor|now left|now constructor].
  - change (let '(_,g,k) := gk_insts_step keep_moves (map move_operand ms)
        defs (gk_uses_step [2;0] defs gen) kill in generated g k).
    cbn [gk_uses_step]. rewrite Y, P0. apply IH; [exact P0|exact Y|].
    destruct Good as (_ & G & Here & K). repeat split; try assumption; [now left|now constructor].
Qed.

Lemma move_gen_kill s d ms :
  rblock_gen_kill keep_moves (mkRBlock 0 [] [] (move_operands (moves s d ms)) []) =
    ([0],[2]).
Proof.
  unfold rblock_gen_kill.
  set (defs := zmap_add_nat 2 tt (ZMap.empty unit)).
  pose proof (move_generation ms defs [0;0;0] [2] eq_refl eq_refl
    ltac:(repeat split; repeat constructor; now left)) as Made.
  change ((let '(_,g,k) :=
    gk_insts_step keep_moves (map move_operand ms) defs [0;0;0] [2] in
    (nset_of_list g,nset_of_list k)) = ([0],[2])).
  destruct (gk_insts_step _ _ _ _ _) as [[out g] k].
  destruct Made as (Gen & G & Kill & K).
  now rewrite (same_points _ _ Gen G), (same_points _ _ Kill K).
Qed.

Lemma move_liveness s d ms :
  rblock_liveness keep_moves (move_rblocks (moves s d ms)) =
    Some (pointer_in,pointer_out,pointer_out).
Proof.
  unfold rblock_liveness. cbn [move_rblocks build_gk_map].
  rewrite move_gen_kill. reflexivity.
Qed.

(** ## The reverse scan

    The reverse scan can have three live sets. Finishing
    the block needs neither register. Before a load it
    needs the pointer, and before a store it needs both
    registers. The mandatory first load supplies the
    value before any store reads it. *)

Lemma move_reverse ms live :
  live = [] \/ live = [0] \/ live = [0;2] ->
  check_rinsts_rev move_homes keep_moves
    (map move_operand ms ++ [write_value;read_value;use_pointer]) live = Some [0].
Proof.
  revert live. induction ms as [|[[] z] ms IH]; intros live [->|[->| ->]].
  all: try reflexivity.
  all: first [apply (IH [0]); right; now left | apply (IH [0;2]); right; now right].
Qed.

Theorem moves_alloc_valid s d ms :
  valid_alloc move_cm [0] (move_rblocks (moves s d ms)) move_homes = true.
Proof.
  unfold valid_alloc.
  change (ZMap.elements move_homes) with ([(0%Z,HR10);(2%Z,HR11)]).
  cbn [classes_eligible rm_domain_acc].
  change (Some (ZMap.add 2%Z tt (ZMap.add 0%Z tt (ZMap.empty unit)))) with keep_moves.
  rewrite move_liveness.
  cbn [move_rblocks check_rblocks rb_insts].
  match goal with
  | |- context[check_rinsts_rev _ _ _ ?finish] => change finish with (@nil nat)
  end.
  unfold rev'. rewrite <- rev_alt. unfold move_operands.
  cbn [moves map rev]. rewrite <- !app_assoc, <- map_rev.
  rewrite move_reverse by now left. reflexivity.
Qed.

(** ## Allocation soundness

    The register allocation theorem compares the operand
    reads of two abstract executions. It asks for a
    well-formed trace of the results that the instructions
    write. It places no restriction on those values. *)

Lemma move_slots_ok slots ms :
  insts_slot_ok move_homes slots (map move_operand ms) [].
Proof.
  induction ms as [|[[] z] ms IH]; [exact I| |].
  - split; [|exact IH]. intros x y [<-|[]] _ _ Unmapped. discriminate.
  - split; [|exact IH]. intros x y [].
Qed.

Lemma move_needs ms :
  forall t, In t (insts_need (map move_operand ms) []) -> t = 0 \/ t = 2.
Proof.
  induction ms as [|[[] z] ms IH]; intros t Needed; [contradiction| |].
  - destruct Needed as [<-|Tail]; [now left|].
    apply live_without_list_in in Tail as [Tail _]. now apply IH.
  - destruct Needed as [<-|[<-|Tail]]; [now right|now left|now apply IH].
Qed.

Theorem moves_reads_agree s d ms slots trace values mach :
  insts_exec_wf (move_operands (moves s d ms)) trace ->
  ms_reg mach HR10 = values 0 ->
  insts_reads_agree move_homes slots (move_operands (moves s d ms)) trace values mach.
Proof.
  intros Run Entry.
  assert (Wf : rblocks_wf (move_rblocks (moves s d ms))) by repeat constructor.
  assert (Slots : insts_slot_ok move_homes slots (move_operands (moves s d ms)) []).
  { split; [intros x y []|apply move_slots_ok]. }
  pose proof (valid_alloc_sound move_cm [0] _ move_homes slots [] trace Wf
    (moves_alloc_valid s d ms) Run Slots) as Sound.
  assert (Inputs : forall t, zmap_find_nat t move_homes = None ->
    In t (cfg_trace_need (move_rblocks (moves s d ms)) O []) -> In t [0]).
  { intros t Unmapped Need.
    change (In t (0 :: insts_need (map move_operand (moves s d ms)) [])) in Need.
    destruct Need as [<-|Rest]; [now left|].
    destruct (move_needs _ _ Rest) as [->| ->]; discriminate. }
  destruct (Sound Inputs) as (_ & _ & Agree).
  assert (Initial : state_agrees move_homes slots [0] values mach).
  { intros t [<-|[]]. exact Entry. }
  exact (proj1 (Agree values mach Initial)).
Qed.

Example moves_collide :
  valid_alloc move_cm [0] (move_rblocks (moves 0%Z 8%Z []))
    (zmap_add_nat 2 HR10 home_pointer) = false.
Proof. reflexivity. Qed.
