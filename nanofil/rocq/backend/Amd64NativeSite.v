(** We start at a check in a block of the compiler's final
    IR. The block need never run in the interpreter. We locate
    the guard in the emitted function and prove its byte count,
    access rights and alignment cover the paired instruction.

    A [[check_ahead|scheduled check]] covers its wider range.
    A [[renew|renewal]] or a [[limit]] check becomes a full
    guard at the current pointer. A [[half_check|half check]]
    tests only its own side of the range. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Single Invariant.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Regs Amd64Lowering
  Amd64Checks Amd64Access Amd64ReusedCheck Amd64Guarded Amd64ProofMaps
  Amd64CheckedPlan Amd64ReusePosition Amd64SelectedAccess Amd64PairedLines.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The check before lowering

    The test and its address determine which guard the compiler
    emits. The address can be any pointer operand the validator
    accepts. The earlier proof of a half check is a separate
    operand. *)

Inductive heap_test (q : name) (v : value) (n : Z) (r : rights) (al : Z)
    : option bound -> inst -> Prop :=
| TestFull : heap_test q v n r al None (Let q A (Check 0 n r al) [v])
| TestEarly own : heap_test q v n r al None (Let q A (CheckAhead 0 n r al own) [v])
| TestRenew prior : heap_test q v n r al None (Let q A (Renew 0 n r al) [Tmp prior;v])
| TestHull low high :
    heap_test q v n r al None (Let q A (RenewHull 0 n r al) [Tmp low;Tmp high;v])
| TestGuard guard : heap_test q v n r al None (Let q A (RenewIf 0 n r al) [v;Tmp guard])
| TestLimit limit : heap_test q v n r al None (Let q A (CheckLimit 0 n r al) [v;Tmp limit])
| TestHalf side earlier :
    heap_test q v n r al (Some side) (Let q A (HalfCheck side 0 n r al) [Tmp earlier;v]).

Lemma test_checked md f b test v q n r al side :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) -> In test (b_insts b) ->
  heap_test q v n r al side test -> checked_module md.
Proof.
  intros Valid Fn Block Here Test. split; [exact Valid|]. unfold module_checked.
  apply existsb_exists. exists (IFunc f). split; [exact Fn|].
  apply existsb_exists. exists b. split; [exact Block|]. apply orb_true_iff. left.
  apply existsb_exists. exists test. split; [exact Here|]. destruct Test; reflexivity.
Qed.

Lemma paired_heap test raw q v n r al side c ac :
  heap_test q v n r al side test -> paired_access test raw q c ac ->
  c = aligned_check side n r al /\ supported_check n al /\
  Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
  access_place ac = AtValue v.
Proof.
  intros Test (storage & dst & Pair & Selected & Zero & Place).
  destruct Test; cbn [prepare_check] in Pair; inversion Pair; subst.
  all: match goal with Eq : AtValue _ = access_place _ |- _ => rewrite <- Eq in Selected end.
  all: split; [reflexivity|].
  all: split; [|split; congruence].
  all: first [apply (proj1 (emitted_span None n r al))
             |apply (proj1 (emitted_span (Some side) n r al))]; assumption.
Qed.

Lemma test_covers md f b test v q n r al side raw rest live out x need :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) -> In test (b_insts b) ->
  heap_test q v n r al side test ->
  checked_inst_rest (fn_src md f) test (raw :: rest) live = Some out ->
  Validate.raw_access raw = Some (q,x,0,need) ->
  covers_operand x need n r al.
Proof.
  intros Md Fn Block Here Test Valid Raw.
  pose proof (validated_inst _ _ _ _ (proj1 Md) Fn Block Here) as Well.
  destruct out as [tail after].
  assert (Ordinary :
    check_fact test = Some (mkFact q v 0 n r al) ->
    access_fact test = Some (mkFact q v 0 n r al) ->
    covers_operand x need n r al).
  { intros Fact Access.
    destruct (checked_inst_rest_check _ _ _ _ _ _ _ _ Fact Access Valid)
      as (i & Eq & Used & _). injection Eq as <- _.
    exact (Amd64ReusedCheck.proof_covers _ _ _ _ _ _ _ Raw Used). }
  destruct Test; try (apply Ordinary; reflexivity).
  cbn [checked_inst_rest] in Valid.
  match type of Valid with (if ?cond then _ else _) = _ => destruct cond end; [discriminate|].
  destruct (proof_use raw q 0 own r al && ahead_transparent raw) eqn:Used; [|discriminate].
  apply andb_true_iff in Used as [Used _].
  destruct (Amd64ReusedCheck.proof_covers _ _ _ _ _ _ _ Raw Used) as [Bytes Rest].
  cbn [valid_inst] in Well. repeat rewrite andb_true_iff in Well.
  assert (Size : valid_op (CheckAhead 0 n r al own) = true) by tauto.
  cbn [valid_op] in Size. rewrite !andb_true_iff, !Z.ltb_lt in Size.
  split; [lia|exact Rest].
Qed.

(** ## The guard in the emitted code

    Address setup can include a pointer calculation. Once the
    address and lower word are in place, both choices use the
    same comparison sequence. We locate it immediately before
    the raw code. *)

Lemma heap_choice rc b reads body ei v side n r al ac :
  access_place ac = AtValue v ->
  access_choice reads body (aligned_check side n r al) ac ei ->
  exists setup i, reinst_lines rc b ei = setup ++
    guard_lines (rc_cx rc) side n r al ++ rraw_access rc b (decimal i) ac.
Proof.
  intros Place Choice.
  destruct Choice as [i|i d o args lower size rights align before after Pair Full Ptr Call Once].
  - exists (rflight_load rc v),i. destruct side;
      cbn [aligned_check reinst_lines rpinst_lines]; now rewrite Place.
  - destruct side; [discriminate|]. injection Full as -> -> ->.
    cbn [reinst_lines]. rewrite app_assoc. eexists. exists (i+1). reflexivity.
Qed.

Theorem emitted_heap_site sy md f pl code b k test raw rest q v side n r al x off need :
  valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  heap_test q v n r al side test ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl -> function_code_allocated sy f pl = Some code ->
  off = 0 /\ supported_check n al /\ covers_operand x need n r al /\
  exists ac pre rc i post,
    Amd64AllocatedChoice.accepted_homes f pl rc /\
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
    code = pre ++ guard_lines (rc_cx rc) side n r al ++
      rraw_access rc (b_label b) (decimal i) ac ++ post.
Proof.
  intros Valid Fn Block Position Test Raw Lower Emit.
  destruct (skipn_cons _ _ _ _ _ Position) as (Head & Next & Bound).
  assert (Special : pass_special test = true) by (destruct Test; reflexivity).
  assert (Pending : pending_check (b_insts b) (S k) = Some test)
    by (cbn [pending_check]; now rewrite Head, Special).
  pose proof (nth_error_In _ _ Head) as Here.
  pose proof (test_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Test) as Md.
  destruct (paired_prefix _ _ _ _ _ _ _ Md Fn Block Position Special)
    as (entry & live & out & Sources & Prefix & Use).
  destruct (paired_lines_from_position sy md f pl code b (S k) raw rest q x off need test
    Md Fn Block Next Pending Raw Lower Emit)
    as (pb & ei & c & ac & rc & pre & post & InPlan & Label & Pair & Selected & Name &
        Member & Choice & Access & Homes & Lines).
  pose proof (paired_access_zero _ _ _ _ _ _ _ _ Raw Access) as Zero. subst off.
  destruct (paired_heap _ _ _ _ _ _ _ _ _ _ Test Access) as (-> & Span & Proven & Place).
  split; [reflexivity|]. split; [exact Span|].
  split; [exact (test_covers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Block Here Test Use Raw)|].
  destruct (heap_choice rc (b_label b) _ _ _ _ _ _ _ _ _ Place Choice) as (setup & i & Guard).
  exists ac,(pre ++ setup),rc,i,post. split; [exact Homes|]. split; [exact Proven|].
  rewrite Lines, Guard. now rewrite !app_assoc.
Qed.
