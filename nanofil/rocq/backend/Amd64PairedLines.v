(** The validator pairs each [[check]] with the instruction
    that first uses its proof. We locate that pair in the
    allocated function. The result identifies the proof name,
    the place that the machine will access and the exact lines
    that the compiler emitted.

    A scheduled check becomes a full check during lowering.
    A local check retains the name and offset of its local
    object. In both cases the raw instruction must add zero
    to the address supplied by the check. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Dominance Single.
From Backend Require Import Asm Plan Abi Layout EmitInst Regs Amd64Lowering Amd64Survives
  Amd64ProofSources Amd64ProofMaps Amd64ProofPrefix Amd64ReusedPlan Amd64ReusePosition
  Amd64AllocatedChoice Amd64SelectedAccess.
From Backend Require Fuse.
From Backend Require Import Amd64FullCheck.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The address and the proof name

    A local check supplies the object's frame location. A
    heap check supplies a value, which need not be a temporary.
    A half check also names an earlier proof. *)

Inductive prepared_pair (q : name) : inst -> Fuse.storage -> op -> place -> Prop :=
| PairLocal x start n rights al :
    let c := CheckLocal x start n rights al in
    prepared_pair q (Let q A c []) Fuse.Local c (AtLocal x start)
| PairFull p n rights al :
    let c := Check 0 n rights al in
    Fuse.emitted_check c = true ->
    prepared_pair q (Let q A c [p]) Fuse.Heap c (AtValue p)
| PairHalf earlier p side n rights al :
    let c := HalfCheck side 0 n rights al in
    Fuse.emitted_check c = true ->
    prepared_pair q (Let q A c [Tmp earlier;p]) Fuse.Heap c (AtValue p).

Definition paired_access test raw q c ac :=
  exists storage dst,
    prepared_pair q (prepare_check test) storage c dst /\
    Fuse.proven_access storage raw q dst = Some ac /\
    Fuse.access_offset ac = 0 /\ access_place ac = dst.

Local Lemma access_fields storage raw q x off need q' dst ac :
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.proven_access storage raw q' dst = Some ac ->
  q' = q /\ Fuse.access_offset ac = off /\ access_place ac = dst.
Proof.
  intro Raw. unfold Fuse.proven_access.
  repeat match goal with
  | |- (match ?t with _ => _ end) = _ -> _ => destruct t eqn:?; try discriminate
  end; intros Found; injection Found as <-; injection Raw as <- _ <- _.
  all: try match goal with
  | H : name_eqb _ _ && _ = true |- _ => apply andb_true_iff in H as [H _]
  end.
  all: split; [symmetry; now apply name_eqb_true|now split].
Qed.

(** ## Consuming both instructions

    A pending test can also check a function pointer. In a
    validated block that case must precede a raw call, so it
    cannot account for this memory operation. Successful fusion
    rules out the other forms unsupported by the emitter. *)

Local Lemma memory_test s test raw rest live tail after q x off need :
  pass_special test = true ->
  checked_inst_rest s test (raw :: rest) live = Some (tail,after) ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  location test = false /\
  exists d c args, prepare_check test = Let d A c args /\ Fuse.reusable (Let d A c args) = None.
Proof.
  intros Special Valid Raw.
  destruct test as [d cls op args| | | | | | | | | | ]; try discriminate Special.
  destruct cls; try discriminate Special.
  - split; [reflexivity|]. unfold prepare_check.
    destruct (prepared_cases (Let d A op args))
      as [Same|(q' & lo & hi & r & al & xs & Full & _)].
    + rewrite Same. destruct op; try discriminate Special; do 3 eexists; split; reflexivity.
    + rewrite Full. do 3 eexists. split; reflexivity.
  - destruct op; try discriminate Special.
    destruct (checked_inst_rest_function_rest _ _ _ _ _ _ _ Valid)
      as [_ [r [xs Pair]]]. injection Pair as -> _. discriminate Raw.
Qed.

Local Lemma raw_prepared raw q x off need rest :
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.prepared_insts (raw :: rest) = raw :: Fuse.prepared_insts rest.
Proof.
  intro Raw. rewrite prepared_cons.
  destruct raw as [d k o args| | | | | | | | | | ]; try reflexivity; try discriminate.
  destruct k; try reflexivity. destruct o; try reflexivity; discriminate.
Qed.

Local Lemma fused_pair test d c args raw q x off need tail fi take :
  prepare_check test = Let d A c args ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  Fuse.fused_inst (Let d A c args) (raw :: tail) = Some (fi,take) ->
  exists ac, fi = FFused c ac /\ take = true /\ paired_access test raw q c ac.
Proof.
  intros Prepared Raw Emit.
  destruct c; try discriminate Emit.
  1: destruct args as [|p [|extra rest]]; try discriminate Emit.
  2: destruct args as [|[earlier| |] [|p [|extra rest]]]; try discriminate Emit.
  3: destruct args; try discriminate Emit.
  all: cbn [Fuse.fused_inst] in Emit;
    destruct (Fuse.proven_access _ _ _ _) as [ac|] eqn:Found; [|discriminate Emit].
  all: try (destruct (Fuse.emitted_check _) eqn:Supported in Emit; [|discriminate Emit]).
  all: destruct (Fuse.access_offset ac =? 0) eqn:Zero in Emit; [|discriminate Emit];
    apply Z.eqb_eq in Zero; injection Emit as <- <-;
    destruct (access_fields _ _ _ _ _ _ _ _ _ Raw Found) as [-> [_ Place]];
    exists ac; split; [reflexivity|]; split; [reflexivity|];
    unfold paired_access; rewrite Prepared;
    do 2 eexists; split; [|exact (conj Found (conj Zero Place))].
  - destruct lo; try discriminate Supported. now constructor.
  - destruct lo; try discriminate Supported. now constructor.
  - constructor.
Qed.

Lemma paired_plan_from_position sy md f pl b k raw rest q x off need test :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  pending_check (b_insts b) k = Some test ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  exists pb c ac, In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FFused c ac)) (pb_insts pb) /\ paired_access test raw q c ac.
Proof.
  intros Md Fn Block Here Pending Raw Lower.
  destruct (validated_position md f b k raw rest Md Fn Block Here)
    as [entry [live [out [_ [_ [Sources [Prefix [_ Walk]]]]]]]].
  rewrite Pending in Prefix, Walk. cbn [step_tail] in Prefix, Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as [tail [after [Valid _]]].
  assert (Special : pass_special test = true).
  { destruct k as [|j]; [discriminate Pending|]. cbn [pending_check] in Pending.
    destruct (nth_error _ _) as [i|]; [|discriminate Pending].
    destruct (pass_special i) eqn:S; [|discriminate Pending]. now injection Pending as <-. }
  destruct (memory_test _ _ _ _ _ _ _ _ _ _ _ Special Valid Raw)
    as [Kept [d [c [args [Prepared Fresh]]]]].
  destruct (lowered_block _ _ _ _ Lower Block) as [code [pb [Built [InPlan [Label Keep]]]]].
  destruct (matching_prefix _ _ _ _ _ _ _ Block Sources Built Prefix)
    as [_ [_ [pr [acc [_ [Run _]]]]]].
  rewrite prepared_cons, Kept, Prepared, (raw_prepared _ _ _ _ _ _ Raw), fused_cons in Run.
  unfold Fuse.fused_step in Run. rewrite Fresh in Run. cbn beta iota in Run.
  destruct (Fuse.fused_inst _ _) as [[fi take]|] eqn:Step; [|discriminate Run].
  destruct (fused_pair _ _ _ _ _ _ _ _ _ _ _ _ Prepared Raw Step) as [ac [-> [-> Pair]]].
  exists pb, c, ac. split; [exact InPlan|]. split; [exact Label|]. split; [|exact Pair].
  apply Keep; [|reflexivity]. exact (fused_member _ _ _ _ _ _ Run (or_introl eq_refl)).
Qed.

(** ## The allocated instructions

    The selector can combine a preceding pointer calculation
    with a full check. We retain its actual choice and the
    allocation that produced the lines, so that a caller can
    reason about the operands in that allocation. *)

Definition paired_lines f pl code b test raw q :=
  exists pb ei c ac rc pre post,
    let eb := build_eblock (plan_reads pl) pb in
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst (FFused c ac)) (pb_insts pb) /\
    In eb (allocated_blocks pl) /\ eb_label eb = b_label b /\ In ei (eb_insts eb) /\
    access_choice (plan_reads pl) (pb_insts pb) c ac ei /\ paired_access test raw q c ac /\
    accepted_homes f pl rc /\
    code = pre ++ reinst_lines rc (b_label b) ei ++ post.

Theorem paired_lines_from_position sy md f pl code b k raw rest q x off need test :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  pending_check (b_insts b) k = Some test ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  paired_lines f pl code b test raw q.
Proof.
  intros Md Fn Block Here Pending Raw Lower Emit.
  destruct (paired_plan_from_position _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Block Here Pending Raw Lower)
    as (pb & c & ac & InPlan & Label & Pair & Access).
  destruct (selected_choice (plan_reads pl) _ _ _ Pair) as [Name [ei [Choice Seen]]].
  pose proof (selected_block_in _ _ InPlan) as Selected.
  destruct (accepted_instruction _ _ _ _ _ _ Lower Emit Selected Seen)
    as (rc & pre & post & Lines & Homes & _).
  exists pb, ei, c, ac, rc, pre, post.
  split; [exact InPlan|]. split; [exact Label|]. split; [exact Pair|].
  split; [exact Selected|]. split; [exact (eq_trans Name Label)|]. split; [exact Seen|].
  split; [exact Choice|]. split; [exact Access|]. split; [exact Homes|].
  unfold plan_reads in Name. now rewrite Name, Label in Lines.
Qed.

Lemma paired_access_zero test raw q c ac x off need :
  Validate.raw_access raw = Some (q,x,off,need) ->
  paired_access test raw q c ac -> off = 0.
Proof.
  intros Raw (storage & dst & _ & Found & Zero & _).
  destruct (access_fields _ _ _ _ _ _ _ _ _ Raw Found) as [_ [Offset _]]. congruence.
Qed.

Corollary paired_zero f pl code b test raw q x off need :
  Validate.raw_access raw = Some (q,x,off,need) ->
  paired_lines f pl code b test raw q -> off = 0.
Proof.
  intros Raw (pb & ei & c & ac & rc & pre & post & _ & _ & _ & _ & _ & _ & _ & Access & _).
  exact (paired_access_zero _ _ _ _ _ _ _ _ Raw Access).
Qed.
