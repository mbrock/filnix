(** The argument is the only input to the register
    allocator's block. A store can read either address
    after the addition. We track which addresses still
    have readers before deciding whether the result
    may occupy the register that held the argument. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs RegsProof Amd64EmitRegisters Amd64PatchBlocks Amd64PatchLive
  Amd64MovesLive Amd64OverlayBlocks Amd64OverlayLive Amd64TwinWords Amd64TwinBlocks Amd64Overlay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.


Definition separate_requests ws :=
  use_pointer :: derive_pointer :: use_address Derived :: map use_destination ws.

Definition separate_blocks ws := [mkRBlock 0 [] [] (separate_requests ws) []].

Definition combined_requests count := use_pointer :: use_pair :: repeat use_pointer count.
Definition combined_blocks count := [mkRBlock 0 [] [] (combined_requests count) []].

Lemma only_base ws :
  uses_of Derived ws = 0 ->
  map use_destination ws = repeat use_pointer (List.length ws).
Proof.
  induction ws as [|[[|] x] ws IH]; [reflexivity| |].
  - intro No. cbn [map List.length repeat]. now rewrite IH.
  - cbn [uses_of]. pose proof (uses_nonnegative Derived ws). lia.
Qed.

Lemma combined_uses side ws :
  combines side ws = true -> uses_of Derived ws = 0.
Proof. destruct side; [discriminate|apply Z.eqb_eq]. Qed.

Theorem register_problem side ws :
  twin_rblocks side ws =
  if combines side ws then combined_blocks (List.length ws) else separate_blocks ws.
Proof.
  unfold twin_rblocks, twin_requests. destruct (combines side ws) eqn:Test; [|reflexivity].
  rewrite only_base by exact (combined_uses _ _ Test). reflexivity.
Qed.

Definition keep_addresses (first : destination) :=
  match first with
  | Base => keep_moves
  | Derived => Some (zmap_add_nat 0 tt (zmap_add_nat 2 tt (ZMap.empty unit)))
  end.

Local Open Scope nat_scope.

Lemma address_generation first ws gen :
  let defs := zmap_add_nat 2 tt (ZMap.empty unit) in
  generated gen [2] ->
  let '(_,g,k) :=
    gk_insts_step (keep_addresses first) (map use_destination ws) defs gen [2] in
  generated g k.
Proof.
  intro defs. revert gen. induction ws as [|[[|] x] ws IH]; intros gen Good.
  - exact Good.
  - assert (More : generated (0 :: gen) [2]).
    { destruct Good as (_ & G & K & H). repeat split; try assumption; [now left|now constructor]. }
    destruct first; exact (IH _ More).
  - destruct first; exact (IH gen Good).
Qed.


Lemma separate_gen_kill first ws :
  rblock_gen_kill (keep_addresses first) (mkRBlock 0 [] [] (separate_requests ws) []) =
    ([0],[2]).
Proof.
  set (defs := zmap_add_nat 2 tt (ZMap.empty unit)).
  pose proof (address_generation first ws [0;0;0]
    ltac:(repeat split; repeat constructor; now left)) as Made.
  assert (Head : rblock_gen_kill (keep_addresses first)
      (mkRBlock 0 [] [] (separate_requests ws) []) =
      (let '(_,g,k) :=
       gk_insts_step (keep_addresses first) (map use_destination ws) defs [0;0;0] [2] in
       (nset_of_list g,nset_of_list k))) by now destruct first.
  rewrite Head.
  destruct (gk_insts_step _ _ _ _ _) as [[out g] k].
  destruct Made as (Gen & G & Kill & K).
  now rewrite (same_points _ _ Gen G), (same_points _ _ Kill K).
Qed.

Lemma separate_liveness first ws :
  rblock_liveness (keep_addresses first) (separate_blocks ws) =
    Some (pointer_in,pointer_out,pointer_out).
Proof.
  unfold rblock_liveness. cbn [separate_blocks build_gk_map].
  rewrite separate_gen_kill. now destruct first.
Qed.


Lemma combined_gen count :
  rblock_gen_kill keep_pointer (mkRBlock 0 [] [] (combined_requests count) []) =
    ([0],[]).
Proof.
  change ((let '(_,g,k) :=
    gk_insts_step keep_pointer (repeat use_pointer count)
      (ZMap.empty unit) [0;0;0] [] in
    (nset_of_list g,nset_of_list k)) = ([0],[])).
  rewrite generate_pointer. cbn beta iota zeta.
  change ([0;0;0]) with (repeat O 3). rewrite <- repeat_app.
  replace (count+3)%nat with (S (count+2)) by lia.
  now rewrite repeated_pointer.
Qed.

Lemma combined_liveness count :
  rblock_liveness keep_pointer (combined_blocks count) =
    Some (pointer_in,pointer_out,pointer_out).
Proof.
  unfold rblock_liveness. cbn [combined_blocks build_gk_map].
  rewrite combined_gen. reflexivity.
Qed.

(** ## Which registers can hold the addresses?

    The allocator gives the first candidate R10.
    The second needs a different register exactly when
    a later store still uses the argument. Either pointer
    can have the greater weight. *)

Definition assigned first (share : bool) :=
  let next := if share then HR10 else HR11 in
  match first with
  | Base => zmap_add_nat 2 next home_pointer
  | Derived => zmap_add_nat 0 next (zmap_add_nat 2 HR10 (ZMap.empty hreg))
  end.

Definition can_share ws := Z.eqb (uses_of Base ws) 0.

Lemma shares_iff ws :
  can_share ws = true <-> Forall (fun w : write_to => fst w = Derived) ws.
Proof.
  unfold can_share. rewrite Z.eqb_eq.
  induction ws as [|[[|] x] ws IH]; [split; now constructor| |].
  - cbn [uses_of]. pose proof (uses_nonnegative Base ws).
    split; [lia|intro All; inversion All; discriminate].
  - cbn [uses_of]. rewrite IH. split; [now constructor|apply Forall_inv_tail].
Qed.


Definition ending := [use_address Derived;derive_pointer;use_pointer].

Lemma different_registers first ws live :
  live = [] \/ live = [0] \/ live = [2] \/ live = [0;2] ->
  check_rinsts_rev (assigned first false) keep_moves
    (map use_destination ws ++ ending) live = Some [0].
Proof.
  revert live. induction ws as [|[[|] x] ws IH]; intros live [->|[->|[->| ->]]].
  all: destruct first; try reflexivity.
  all: first [apply (IH [0]); right; now left
             |apply (IH [2]); right; right; now left
             |apply (IH [0;2]); right; right; now right].
Qed.

Lemma same_register first ws live :
  Forall (fun w : write_to => fst w = Derived) ws ->
  live = [] \/ live = [2] ->
  check_rinsts_rev (assigned first true) keep_moves
    (map use_destination ws ++ ending) live = Some [0].
Proof.
  intro Good. revert live.
  induction Good as [|[to x] ws Here Good IH]; intros live [->| ->].
  all: try (destruct first; reflexivity).
  all: cbn [fst] in Here; subst to; destruct first; apply (IH [2]); now right.
Qed.

Lemma split_valid first ws :
  valid_alloc twin_cm [0] (separate_blocks ws) (assigned first (can_share ws)) = true.
Proof.
  unfold valid_alloc.
  set (rm := assigned first (can_share ws)).
  set (next := if can_share ws then HR10 else HR11).
  assert (Names : ZMap.elements rm =
    match first with
    | Base => [(0%Z,HR10);(2%Z,next)]
    | Derived => [(0%Z,next);(2%Z,HR10)]
    end) by now destruct first.
  unfold rm in *. rewrite Names.
  destruct first.
  all: cbn [classes_eligible rm_domain_acc].
  all: change (Some (ZMap.add 2%Z tt (ZMap.add 0%Z tt (ZMap.empty unit)))) with
       (keep_addresses Base).
  all: rewrite separate_liveness.
  all: cbn [separate_blocks check_rblocks rb_insts].
  all: match goal with
       | |- context[check_rinsts_rev _ _ _ ?finish] => change finish with (@nil nat)
       end.
  all: unfold rev'; rewrite <- rev_alt; cbn [separate_requests rev]; rewrite <- map_rev, <- !app_assoc.
  all: fold ending; change (keep_addresses Base) with keep_moves.
  all: destruct (can_share ws) eqn:Shared.
  all: first [rewrite same_register by (first [now left|apply Forall_rev, shares_iff; exact Shared])
             |rewrite different_registers by now left].
  all: reflexivity.
Qed.


Lemma combined_reverse count live :
  live = [] \/ live = [0] ->
  check_rinsts_rev home_pointer keep_pointer
    (repeat use_pointer count ++ [use_pair;use_pointer]) live = Some [0].
Proof.
  revert live. induction count as [|count IH]; intros live [->| ->]; try reflexivity.
  all: apply (IH [0]); now right.
Qed.

Lemma combined_valid count :
  valid_alloc twin_cm [0] (combined_blocks count) home_pointer = true.
Proof.
  unfold valid_alloc.
  change (ZMap.elements home_pointer) with ([(0%Z,HR10)]).
  cbn [classes_eligible rm_domain_acc].
  change (Some (ZMap.add 0%Z tt (ZMap.empty unit))) with keep_pointer.
  rewrite combined_liveness.
  cbn [combined_blocks check_rblocks rb_insts].
  match goal with
  | |- context[check_rinsts_rev _ _ _ ?finish] => change finish with (@nil nat)
  end.
  unfold rev'. rewrite <- rev_alt. cbn [combined_requests rev].
  rewrite rev_repeat, <- app_assoc, combined_reverse by now left. reflexivity.
Qed.

Definition twin_homes first side ws :=
  if combines side ws then home_pointer else assigned first (can_share ws).

Theorem twin_alloc_valid first side ws :
  valid_alloc twin_cm [0] (twin_rblocks side ws) (twin_homes first side ws) = true.
Proof.
  unfold twin_homes. rewrite register_problem.
  destruct (combines side ws); [apply combined_valid|apply split_valid].
Qed.


(** ## Reading the allocated operands

    A well-formed trace gives the abstract result of
    each instruction. Once the incoming register carries
    the argument, every operand in that trace agrees
    with the read before allocation. The slot map can
    be arbitrary because all operands have registers. *)

Definition address_register first (share : bool) to :=
  match first,to with
  | Base,Base | Derived,Derived => HR10
  | _,_ => if share then HR10 else HR11
  end.

Definition argument_register first side ws :=
  if combines side ws then HR10 else address_register first (can_share ws) Base.

Lemma where_assigned first share to :
  zmap_find_nat (pointer_id to) (assigned first share) = Some (address_register first share to).
Proof. now destruct first,to. Qed.

Lemma destination_assigned first share ws :
  Forall (in_registers (assigned first share)) (map use_destination ws).
Proof.
  induction ws as [|w ws IH]; constructor; [|exact IH].
  intros t [<-|[]]. rewrite where_assigned. discriminate.
Qed.

Lemma separate_assigned first share ws :
  Forall (in_registers (assigned first share)) (separate_requests ws).
Proof.
  constructor.
  - intros t [<-|[]]. destruct first; discriminate.
  - constructor.
    + intros t [<-|[<-|[<-|[]]]]; destruct first; discriminate.
    + constructor; [|apply destination_assigned].
      intros t [<-|[]]. destruct first; discriminate.
Qed.

Lemma twin_assigned first side ws :
  Forall (in_registers (twin_homes first side ws)) (twin_requests side ws).
Proof.
  unfold twin_requests,twin_homes. destruct (combines side ws) eqn:Test.
  - rewrite only_base by exact (combined_uses _ _ Test).
    constructor; [intros t [<-|[]]; discriminate|].
    constructor; [intros t [<-|[<-|[]]]; discriminate|].
    apply pointer_assigned. discriminate.
  - apply separate_assigned.
Qed.

Theorem twin_reads_agree first side ws slots trace values mach :
  insts_exec_wf (twin_requests side ws) trace ->
  ms_reg mach (argument_register first side ws) = values 0 ->
  @insts_reads_agree Z (twin_homes first side ws) slots (twin_requests side ws) trace values mach.
Proof.
  intros Run Entry.
  eapply register_reads_agree; [exact (twin_alloc_valid first side ws)|apply twin_assigned|exact Run|].
  intros t [<-|[]]. unfold argument_register in Entry. unfold twin_homes.
  destruct (combines side ws); [exact Entry|now destruct first].
Qed.
