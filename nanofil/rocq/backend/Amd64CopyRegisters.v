(** The address and counter must survive a possible
    call to the runtime. The copied word and the
    decremented count occupy disjoint parts of one
    trip. The same scratch register can hold them. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Validate.
From Backend Require Import Regs RegsProof Amd64PatchBlocks Amd64PatchLive
  Amd64WordMoves Amd64MovesBlocks Amd64MovesLive Amd64CopyBlocks Amd64EmitSort Amd64EmitRegisters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.


(** Both candidate orders produce the same assignment.
    The insertion order in the map changes when the body
    ends immediately after the first store. *)
Definition copy_homes (short : bool) :=
  let p := zmap_add_nat 0 HRbx (ZMap.empty hreg) in
  let body :=
    if short then zmap_add_nat 4 HR10 (zmap_add_nat 2 HR12 (zmap_add_nat 5 HR10 p))
    else zmap_add_nat 2 HR12 (zmap_add_nat 5 HR10 (zmap_add_nat 4 HR10 p)) in
  zmap_add_nat 1 HR12 body.

Definition copy_order := [0;4;5;2;1].
Definition copy_targets :=
  fst (take_candidates_acc candidate_cap (map (fun i => (0%Z,i)) copy_order)
    (ZMap.empty unit) []).
Definition copy_domain :=
  rm_domain_acc (ZMap.elements (copy_homes false)) (ZMap.empty unit).

(** The allocator scans candidates in order of weight.
    The validator visits them in numerical order. We
    use the same proof for the two resulting maps. *)
Definition copy_keep (allocating : bool) :=
  if allocating then Some copy_targets else Some copy_domain.

Definition trip_defs (defs : ZMap.t unit) :=
  zmap_find_nat 0 defs = None /\ zmap_find_nat 2 defs = Some tt /\
  zmap_find_nat 4 defs = Some tt.
Definition trip_values (gen kill : list nat) :=
  In 0 gen /\ Forall (eq 0) gen /\ forall t, In t kill <-> t = 2 \/ t = 4.

Lemma trip_generation allocating ms defs gen kill :
  trip_defs defs ->
  trip_values gen kill ->
  let '(d,g,k) := gk_insts_step (copy_keep allocating) (map copy_operand ms) defs gen kill in
    trip_defs d /\ trip_values g k.
Proof.
  revert defs gen kill. induction ms as [|[[] z] ms IH]; intros defs gen kill Known Good.
  - now split.
  - destruct Known as (P0 & I & Y). destruct Good as (_ & G & K).
    assert (New : trip_defs (zmap_add_nat 4 tt defs)).
    { unfold trip_defs, zmap_find_nat, zmap_add_nat.
      rewrite !ZF.add_neq_o by discriminate. rewrite ZF.add_eq_o by reflexivity. auto. }
    assert (Values : trip_values (gk_uses_step [0] defs gen) (4 :: kill)).
    { cbn [gk_uses_step]. rewrite P0. repeat split; [now left|now constructor| |].
      all: cbn [In]; intro; specialize (K t); intuition congruence. }
    destruct allocating; exact (IH _ _ _ New Values).
  - assert (Values : trip_values (gk_uses_step [4;0] defs gen) kill).
    { destruct Known as (P0 & I & Y). destruct Good as (_ & G & K).
      cbn [gk_uses_step]. rewrite Y,P0. split; [now left|]. split; [now constructor|exact K]. }
    destruct allocating; exact (IH _ _ _ Known Values).
Qed.


Lemma trip_kills kill : (forall t, In t kill <-> t = 2 \/ t = 4) ->
  nset_of_list (5 :: kill) = [2;4;5].
Proof.
  intro K. apply sort_support; [repeat constructor| |].
  all: intro t; cbn [In]; rewrite K; intuition congruence.
Qed.

Lemma generation_app keep xs ys defs gen kill :
  gk_insts_step keep (xs ++ ys) defs gen kill =
    let '(d,g,k) := gk_insts_step keep xs defs gen kill in
    gk_insts_step keep ys d g k.
Proof.
  revert defs gen kill. induction xs as [|x xs IH]; intros defs gen kill; [reflexivity|].
  cbn [app gk_insts_step]. destruct (gk_defs_step _ _ _). apply IH.
Qed.

Lemma copy_generation allocating s d ms bi succs :
  rblock_gen_kill (copy_keep allocating)
    (mkRBlock bi succs [(2,[(0,Some 1);(1,Some 5)])] (copy_operands (moves s d ms)) [5]) =
    ([0],[2;4;5]).
Proof.
  set (defs := zmap_add_nat 4 tt (zmap_add_nat 2 tt (ZMap.empty unit))).
  assert (Start : trip_values [0;0;0] [4;2]).
  { split; [now left|]. split; [repeat constructor|]. intro t; cbn [In]; intuition congruence. }
  pose proof (trip_generation allocating ms defs _ _ ltac:(repeat split) Start) as Made.
  transitivity (let '(r,g,k) := gk_insts_step (copy_keep allocating) (map copy_operand ms ++ [decrement])
        defs [0;0;0] [4;2] in
    (nset_of_list (gk_uses_step [5] r g),
     nset_of_list k)).
  - destruct allocating; reflexivity.
  - rewrite generation_app. destruct (gk_insts_step _ _ _ _ _) as [[out g] k].
    destruct Made as ((_ & I & _) & Gen & G & K).
    destruct allocating.
    all: change ((nset_of_list (gk_uses_step [5] (zmap_add_nat 5 tt out) (gk_uses_step [2] out g)),
      nset_of_list (5 :: k)) = ([0],[2;4;5])).
    all: cbn [gk_uses_step]; rewrite I.
    all: unfold zmap_find_nat, zmap_add_nat; rewrite ZF.add_eq_o by reflexivity.
    all: now rewrite (same_points _ _ Gen G), (trip_kills _ K).
Qed.


Definition copy_in :=
  zmap_add_nat 0 [0;1] (zmap_add_nat 1 [0] (ZMap.empty (list nat))).
Definition copy_out :=
  zmap_add_nat 2 [] (zmap_add_nat 1 [0;5] (zmap_add_nat 0 [0;1] (ZMap.empty (list nat)))).
Definition copy_across :=
  zmap_add_nat 2 [] (zmap_add_nat 1 [0] (zmap_add_nat 0 [0] (ZMap.empty (list nat)))).

Lemma copy_live_sets allocating s d ms :
  rblock_liveness (copy_keep allocating) (copy_rblocks (moves s d ms)) =
    Some (copy_in,copy_out,copy_across).
Proof.
  unfold rblock_liveness. cbn [copy_rblocks build_gk_map].
  rewrite copy_generation. destruct allocating; reflexivity.
Qed.

(** ## The reverse scan

    The reverse scan begins at the jump with the
    address and the new counter. The subtraction
    replaces the new counter with the old one.
    Each store needs the most recent word, and
    each load kills that need. *)

Lemma copy_reverse short ms live :
  live = [0;2] \/ live = [0;2;4] ->
  check_rinsts_rev (copy_homes short) (copy_keep false)
    (map copy_operand ms ++ [copy_operand (Move Write 0);copy_operand (Move Read 0);use_pointer])
    live = Some [0;2].
Proof.
  revert live. induction ms as [|[[] z] ms IH]; intros live [->| ->]; destruct short.
  all: try reflexivity.
  all: first [apply (IH [0;2]); now left | apply (IH [0;2;4]); now right].
Qed.

Theorem copy_alloc_valid short s d ms :
  valid_alloc copy_cm [0;1] (copy_rblocks (moves s d ms)) (copy_homes short) = true.
Proof.
  unfold valid_alloc.
  assert (Homes : ZMap.elements (copy_homes short) =
    [(0%Z,HRbx);(1%Z,HR12);(2%Z,HR12);(4%Z,HR10);(5%Z,HR10)])
    by (destruct short; reflexivity).
  rewrite Homes. cbn [classes_eligible].
  change (Some (rm_domain_acc _ _)) with (copy_keep false).
  rewrite copy_live_sets.

  assert (Reverse : check_rinsts_rev (copy_homes short) (copy_keep false)
    (rev' (copy_operands (moves s d ms))) [0;5] = Some [0;2]).
  { unfold rev', copy_operands. rewrite <- rev_alt. cbn [rev]. rewrite rev_app_distr.
    cbn [moves map rev app]. rewrite <- !app_assoc, <- map_rev.
    destruct short; apply (copy_reverse _ (rev ms) [0;2]); now left. }
  cbn [copy_rblocks check_rblocks rb_insts].
  match goal with
  | |- context[check_rinsts_rev _ _ (rev' (copy_operands _)) ?finish] =>
      change finish with ([0;5])
  end.
  rewrite Reverse. destruct short; reflexivity.
Qed.

(** R11 has no conflicts inside the trip. The arm that
    can call the runtime still rules it out for the
    address and the counter. *)
Example volatile_header :
  let bad i := valid_alloc copy_cm [0;1] (copy_rblocks (moves 0 1 slide))
    (zmap_add_nat i HR11 (copy_homes false)) in
  bad 0 = false /\ bad 2 = false /\ bad 4 = true.
Proof. repeat split. Qed.

(** ## The value of each read

    The earlier allocation proof lets us consider any
    number of trips. Each instruction supplies a list
    of results of the right length. The two executions
    must agree on all reads even if every poll changes
    the caller-saved registers. *)

Lemma copy_assigned short ms :
  Forall (block_assigned (copy_homes short)) (copy_rblocks ms).
Proof.
  assert (Body : Forall (in_registers (copy_homes short)) (copy_operands ms)).
  { unfold copy_operands. constructor.
    - intros t [<-|[]]. destruct short; discriminate.
    - apply Forall_app. split.
      + induction ms as [|[[] z] ms IH]; [constructor| |].
        all: constructor; [|exact IH]; intros t [<-|[<-|[]]]; destruct short; discriminate.
      + constructor; [|constructor]. intros t [<-|[<-|[]]]; destruct short; discriminate. }
  constructor.
  - split; [constructor|]. split; [intros t []|]. split; [intros t []|intros pred t []].
  - constructor.
    + split; [exact Body|]. split; [intros t [<-|[]]; destruct short; discriminate|].
      split; [intros t [<-|[]]; destruct short; discriminate|].
      intros [|[|pred]] t; [| |intros []].
      all: intros [<-|[]]; destruct short; discriminate.
    + constructor; [|constructor]. split; [constructor|].
      split; [intros t []|]. split; [intros t []|intros pred t []].
Qed.

Theorem copy_reads_agree short s d ms slots tr exit_ies values mach :
  let blocks := copy_rblocks (moves s d ms) in
  cfg_trace_valid blocks 0 tr exit_ies ->
  state_agrees (copy_homes short) slots [0;1] values mach ->
  @cfg_trace_agrees Z (copy_homes short) slots blocks 0 tr exit_ies values mach.
Proof.
  apply (cfg_register_reads_agree copy_cm [0;1]).
  - repeat constructor.
  - apply copy_alloc_valid.
  - apply copy_assigned.
Qed.
