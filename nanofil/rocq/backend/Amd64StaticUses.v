(** Which instruction did the compiler emit for a given
    [[raw-access|raw access]] in the final IR? We answer this
    question from the position of the instruction in its block.
    The answer also covers blocks that the interpreter never
    visits.

    A test right before the access supplies a heap pointer or
    the frame location of a local object. Otherwise the compiler
    reloads the pointer named by a live fact. In that case the
    [[validator]] can justify the access with a single range or
    with the hull of several ranges. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Cfg Validate Evidence Walk Single Invariant.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Compile
  Amd64ProofMaps Amd64ProofPrefix Amd64ReusedPlan Amd64ReusePosition
  Amd64PairedLines Amd64Compiled Amd64RawAuthority Amd64CompiledAccess Amd64NativeSite.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.

(** ## The instruction at a position

    A raw load, store or [[cas]] places the module in the
    checked stage. We can therefore recover the validator's
    decision at the given position directly from its scan. *)

Lemma raw_position_checked md f b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  checked_module md.
Proof.
  intros Valid Fn Block Here Raw. split; [exact Valid|]. unfold module_checked.
  apply existsb_exists. exists (IFunc f). split; [exact Fn|].
  apply existsb_exists. exists b. split; [exact Block|]. apply orb_true_iff. left.
  apply existsb_exists. exists raw. split.
  - destruct (skipn_cons _ _ _ _ _ Here) as [Index _]. exact (nth_error_In _ _ Index).
  - destruct raw as [d cls op vs| | | | | | | | | | ]; try reflexivity; try discriminate.
    destruct op; try reflexivity; discriminate.
Qed.

Lemma pending_before ins k test raw rest :
  skipn k ins = raw :: rest -> pending_check ins k = Some test ->
  exists j, k = S j /\ skipn j ins = test :: raw :: rest.
Proof.
  destruct k as [|j]; [discriminate 2|]. intros Here Pending.
  cbn [pending_check] in Pending.
  destruct (nth_error ins j) as [i|] eqn:Index; [|discriminate].
  destruct (pass_special i); [|discriminate]. injection Pending as ->.
  exists j. split; [reflexivity|]. revert ins Here Index.
  induction j as [|j IH]; intros [|i ins] Here Index; try discriminate.
  - cbn [nth_error] in Index. injection Index as ->. cbn [skipn] in *. now rewrite Here.
  - exact (IH ins Here Index).
Qed.

(** ## The test that fusion consumed

    Lowering turns a [[check_ahead|scheduled check]] into a
    full [[check]]. We recover the original test here so that
    each case describes the unmodified final IR. *)

Definition paired_test q test :=
  (exists v n r al side, heap_test q v n r al side test) \/
  (exists id start n r al, test = Let q A (CheckLocal id start n r al) []).

Local Lemma original_check test :
  prepare_check test = test \/
  exists q lo hi r al own args,
    test = Let q A (CheckAhead lo hi r al own) args.
Proof.
  destruct test as [d cls op args| | | | | | | | | | ]; try now left.
  destruct cls; try now left. destruct op; try now left.
  right. do 7 eexists. reflexivity.
Qed.

Lemma paired_test_shape test raw q c ac :
  paired_access test raw q c ac -> paired_test q test.
Proof.
  intros (storage & dst & Pair & _). unfold paired_test.
  destruct (original_check test) as [Same|(d & lo & hi & r & al & own & args & ->)].
  - rewrite Same in Pair. destruct Pair.
    + right. do 5 eexists. reflexivity.
    + left. do 5 eexists. apply TestFull.
    + left. do 5 eexists. apply TestHalf.
  - cbn [prepare_check] in Pair. inversion Pair; subst.
    left. do 5 eexists. apply TestEarly.
Qed.

(** ## The operand that fusion selected

    When the previous instruction leaves no pending test, the
    validator looks up the proof name. Fusion can find a pointer
    in the current block or in a table for the whole function.
    Either lookup must select the pointer of that very fact. *)

Definition static_reuse md f pl code b k raw q :=
  exists live fa,
    position_facts md f b k = Some (live,None) /\
    fact_of q live = Some fa /\
    (covered_access raw q (f_lo fa) (f_hi fa) (f_r fa) (f_al fa) = true \/
     hull_covered raw q (f_p fa) (f_lo fa) (f_al fa) live (s_once (fn_src md f)) = true) /\
    reuse_plan_at pl b raw q (f_p fa) /\
    reused_in_code f pl code b raw q (f_p fa).

Lemma static_reuse_in_function sy md f pl code b k raw rest q x off need :
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  pending_check (b_insts b) k = None ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  static_reuse md f pl code b k raw q.
Proof.
  intros Md Fn Block Here Pending Raw Lower Emit.
  destruct (validated_position _ _ _ _ _ _ Md Fn Block Here)
    as (entry & live & out & _ & At & Source & Prefix & _ & Walk).
  rewrite Pending in At, Prefix, Walk. cbn [step_tail] in Prefix, Walk.
  destruct (walks_cons _ _ _ _ _ Walk) as (tail & after & Valid & _).
  rewrite checked_inst_rest_generic in Valid by exact (raw_access_not_special _ _ Raw).
  destruct (generic_rest_shape _ _ _ _ _ _ Valid) as [_ [_ Lookup]].
  destruct (Lookup _ _ _ _ Raw) as (fa & Fact & Covers).
  exists live,fa. split; [exact At|]. split; [exact Fact|]. split; [exact Covers|].
  destruct (lowered_block _ _ _ _ Lower Block) as (ins & pb & Built & Plan & Label & Keep).
  destruct (matching_prefix _ _ _ _ _ _ _ Block Source Built Prefix)
    as (_ & Sources & pr & acc & _ & Run & Agree).
  destruct (emitted_operand _ _ _ _ _ _ _ _ _ _ Raw Run)
    as (p & ac & Selected & Access & _ & End).
  rewrite (operand_agrees _ _ _ _ _ _ _ Sources Agree Fact Selected).
  assert (Member : In (PInst (FReused ac)) (pb_insts pb)).
  { apply Keep; [|reflexivity]. exact (fused_member _ _ _ _ _ _ End (or_introl eq_refl)). }
  assert (Reuse : reuse_plan_at pl b raw q p).
  { exists pb,ac. exact (conj Plan (conj Label (conj Member Access))). }
  split; [exact Reuse|]. unfold reused_in_code. destruct (setjmp_func f).
  - injection Emit as <-. exists ac. exact (conj Access (stack_instruction _ _ _ _ Plan Label Member)).
  - exact (reuse_plan_lines _ _ _ _ _ _ _ _ Reuse Lower Emit).
Qed.

(** ## All raw accesses in the emitted functions

    The position fixes which case applies. Both branches locate
    the emitted lines, including functions that use the stack
    emitter because they call [setjmp]. *)

Definition static_access md f pl code b k raw rest q off :=
  match pending_check (b_insts b) k with
  | Some test =>
      off = 0%Z /\
      (exists j, k = S j /\ skipn j (b_insts b) = test :: raw :: rest) /\
      paired_test q test /\
      paired_in_code f pl code b test raw q
  | None => static_reuse md f pl code b k raw q
  end.

Theorem static_access_in_function sy md f pl code b k raw rest q x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (Emit.function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  static_access md f pl code b k raw rest q off.
Proof.
  intros Valid Fn Block Here Raw Lower Emit.
  pose proof (raw_position_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Raw) as Md.
  unfold static_access. destruct (pending_check (b_insts b) k) as [test|] eqn:Pending.
  - destruct (paired_plan_from_position sy md f pl b k raw rest q x off need test
      Md Fn Block Here Pending Raw Lower) as (pb & c & ac & Plan & Label & Member & Pair).
    split; [exact (paired_access_zero _ _ _ _ _ _ _ _ Raw Pair)|].
    split; [exact (pending_before _ _ _ _ _ Here Pending)|].
    split; [exact (paired_test_shape _ _ _ _ _ Pair)|].
    unfold paired_in_code. destruct (setjmp_func f).
    + injection Emit as <-. exists c,ac.
      exact (conj Pair (stack_instruction _ _ _ _ Plan Label Member)).
    + exact (paired_lines_from_position sy md f pl code b k raw rest q x off need test
        Md Fn Block Here Pending Raw Lower Emit).
  - exact (static_reuse_in_function sy md f pl code b k raw rest q x off need
      Md Fn Block Here Pending Raw Lower Emit).
Qed.

Definition static_uses md outputs :=
  forall ordinal f,
    let sy := module_symbols md in
    nth_error md ordinal = Some (IFunc f) ->
    exists pl code,
      nth_error outputs ordinal = Some [code] /\
      lower_function sy f = Some pl /\
      (if setjmp_func f then Some (Emit.function_code false pl)
       else function_code_allocated sy f pl) = Some code /\
      forall b k raw rest q x off need,
        In b (fn_blocks f) -> skipn k (b_insts b) = raw :: rest ->
        Validate.raw_access raw = Some (q,x,off,need) ->
        static_access md f pl code b k raw rest q off.

Theorem validated_static_uses md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  static_uses md outputs.
Proof.
  intros Valid Forced ordinal f sy Item.
  destruct (emitted_function_piece _ _ _ _ Forced Item) as (pl & code & Lower & Emit & Piece).
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  intros b k raw rest q x off need Block Here Raw.
  exact (static_access_in_function sy md f pl code b k raw rest q x off need
    Valid (nth_error_In _ _ Item) Block Here Raw Lower Emit).
Qed.
