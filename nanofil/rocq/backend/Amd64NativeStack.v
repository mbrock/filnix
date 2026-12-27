(** A call to setjmp makes the compiler keep the function's
    temporaries on the stack. The stack emitter reloads the
    address and its [[lower]] word before the [[check]].
    Every attempt to reach the following access must pass
    those tests on this visit. *)

From Stdlib Require Import List ZArith Bool Lia.
From Nanofil Require Import Term Maps Syntax Cfg Values Memory Evidence Walk Single Invariant.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout EmitInst Emit Regs Checks Compile
  Amd64Checks Amd64Access Amd64ReusedCheck Amd64Guarded Amd64CheckedPlan
  Amd64ReusePosition Amd64PairedLines Amd64Compiled Amd64CompiledAccess
  Amd64LoopTrace Amd64LoopGuard Amd64LoopAttempt Amd64NativePolicy
  Amd64NativeOperand Amd64NativeSite Amd64NativeCompilation
  Amd64StackOperand Amd64CompiledSetup Amd64CompiledTrace Amd64LoopOperand
  Amd64NativeAtomic Amd64NativeTransfer Amd64NativeTransferStack.
From Backend Require Fuse.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## Locating the guard

    The validation rules give the width, required rights
    and alignment for each access. We recover the emitted
    sequence at the corresponding instruction in the plan. *)

Theorem stack_site sy md f pl b k test raw rest q v side n r al x off need :
  Validate.valid md = Some true -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = test :: raw :: rest ->
  heap_test q v n r al side test -> Validate.raw_access raw = Some (q,x,off,need) ->
  lower_function sy f = Some pl ->
  off = 0%Z /\ supported_check n al /\ covers_operand x need n r al /\
  exists ac pre i post,
    let code := Emit.function_code false pl in
    let cx := plan_ctx pl in
    let prefix := guard_lines cx side n r al in
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
    code = pre ++ prefix ++ EmitInst.raw_access cx (b_label b) (decimal i) ac ++ post.
Proof.
  intros Valid Fn Block Position Test Raw Lower.
  destruct (skipn_cons _ _ _ _ _ Position) as (Head & Next & _).
  assert (Special : pass_special test = true) by (destruct Test; reflexivity).
  assert (Pending : pending_check (b_insts b) (S k) = Some test)
    by (cbn [pending_check]; now rewrite Head, Special).
  pose proof (nth_error_In _ _ Head) as Here.
  pose proof (test_checked _ _ _ _ _ _ _ _ _ _ Valid Fn Block Here Test) as Md.
  destruct (paired_prefix _ _ _ _ _ _ _ Md Fn Block Position Special)
    as (entry & live & out & _ & _ & Use).
  destruct (paired_plan_from_position sy md f pl b (S k) raw rest q x off need test
    Md Fn Block Next Pending Raw Lower) as (pb & c & ac & Plan & Label & Inst & Pair).
  pose proof (paired_access_zero _ _ _ _ _ _ _ _ Raw Pair) as Zero. subst off.
  destruct (paired_heap _ _ _ _ _ _ _ _ _ _ Test Pair) as (-> & Span & Proven & Place).
  pose proof (test_covers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Md Fn Block Here Test Use Raw)
    as Covers.
  split; [reflexivity|]. split; [exact Span|]. split; [exact Covers|].
  destruct (stack_instruction _ _ _ _ Plan Label Inst)
    as (_ & i & pre & post & _ & _ & _ & Lines).
  exists ac,(pre ++ flight_load (plan_ctx pl) v),i,post.
  intros code cx prefix. split; [exact Proven|].
  unfold code, cx, prefix, guard_lines. rewrite Lines.
  destruct side; cbn [aligned_check inst_lines]; now rewrite Place, !app_assoc.
Qed.

(** ## The compiler's choice of emitter

    We find the function by its position in the module.
    Either emitter puts the check immediately before the
    selected memory operation. The two emitters can use
    different moves between the check and the operand. *)

Definition heap_implementation f pl code b raw q v side n r al x need :=
  exists ac pre i post,
    let start cx := List.length pre + List.length (guard_lines cx side n r al) in
    let index := decimal i in
    Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
    if setjmp_func f then
      let cx := plan_ctx pl in
      code = pre ++ guard_lines cx side n r al ++
        EmitInst.raw_access cx (b_label b) index ac ++ post /\
      stack_tested_site code pre cx ac side n r al x need /\
      (side = None -> forall rt hs entry s,
        full_attempts rt hs entry code s (start cx) (stack_payload_offset ac) ac x need)
    else
      exists rc,
        Amd64AllocatedChoice.accepted_homes f pl rc /\
        code = pre ++ guard_lines (rc_cx rc) side n r al ++
          rraw_access rc (b_label b) index ac ++ post /\
        tested_site code pre rc (b_label b) index ac side n r al x need /\
        forall rt hs entry s,
          native_tested_atomic rt hs entry code s (start (rc_cx rc)) side x need rc ac /\
          (side = None ->
            full_attempts rt hs entry code s (start (rc_cx rc)) (payload_offset rc ac) ac x need).

Definition native_functions md outputs :=
  forall ordinal f,
    let sy := module_symbols md in
    nth_error md ordinal = Some (IFunc f) ->
    exists pl code,
      nth_error outputs ordinal = Some [code] /\
      lower_function sy f = Some pl /\
      (if setjmp_func f then Some (Emit.function_code false pl)
       else function_code_allocated sy f pl) = Some code /\
      forall b k test raw rest q v side n r al x off need,
        In b (fn_blocks f) -> skipn k (b_insts b) = test :: raw :: rest ->
        heap_test q v n r al side test -> Validate.raw_access raw = Some (q,x,off,need) ->
        off = 0%Z /\ supported_check n al /\ covers_operand x need n r al /\
        heap_implementation f pl code b raw q v side n r al x need.

Local Lemma after_prefix (code pre prefix body post : list line) :
  code = pre ++ prefix ++ body ++ post ->
  placed_at code (List.length pre + List.length prefix) body.
Proof.
  intro Code. rewrite Code, app_assoc, <- List.length_app. apply placed_in_piece.
Qed.

Theorem validated_native_functions md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  native_functions md outputs.
Proof.
  intros Valid Forced ordinal f sy Item.
  destruct (emitted_function_piece _ _ _ _ Forced Item) as (pl & code & Lower & Emit & Piece).
  exists pl,code. split; [exact Piece|]. split; [exact Lower|]. split; [exact Emit|].
  intros b k test raw rest q v side n r al x off need Block Here Check Raw.
  pose proof (nth_error_In _ _ Item) as Fn.
  unfold heap_implementation. destruct (setjmp_func f) eqn:Stack.
  - injection Emit as <-.
    destruct (stack_site sy md f pl b k test raw rest q v side n r al x off need
      Valid Fn Block Here Check Raw Lower)
      as (-> & Size & Covers & ac & pre & i & post & Selected & Code).
    split; [reflexivity|]. split; [exact Size|]. split; [exact Covers|].
    exists ac,pre,i,post. split; [exact Selected|]. split; [exact Code|].
    pose proof (stack_tested_lines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Size Covers Selected Raw Code) as Site.
    split; [exact Site|]. intros -> rt hs entry s.
    eapply stack_full_attempt_safe; [exact Selected|exact Raw| |exact (proj1 (Site rt hs entry s))].
    exact (after_prefix _ _ _ _ _ Code).
  - destruct (emitted_heap_site sy md f pl code b k test raw rest q v side n r al x off need
      Valid Fn Block Here Check Raw Lower Emit)
      as (-> & Size & Covers & ac & pre & rc & i & post & Homes & Selected & Code).
    split; [reflexivity|]. split; [exact Size|]. split; [exact Covers|].
    exists ac,pre,i,post. split; [exact Selected|].
    exists rc. split; [exact Homes|]. split; [exact Code|].
    pose proof (tested_lines _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Size Covers Selected Raw Code) as Site.
    split; [exact Site|]. intros rt hs entry s.
    pose proof (proj1 (Site rt hs entry s)) as Entry.
    pose proof (after_prefix _ _ _ _ _ Code) as Body. split.
    + exact (native_atomic_calls _ _ _ _ _ _ _ _ _ _ _ _ _ Body Entry).
    + intros ->. exact (full_attempt_safe _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Selected Raw Body Entry).
Qed.

(** Both compiler entry points select a valid final module.
    The guard at a paired heap access enforces the tests
    specified by that module on every visit. The result
    concerns execution inside the selected procedure. It
    does not model a jump back from another procedure. *)
Theorem compiled_native_functions mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs /\ setup_runs md outputs /\ authorized_runs md outputs /\
    trace_runs md outputs /\ native_functions md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_traces _ _ _ _ Build Forced)
    as (md & Final & Valid & Same & Safe & Setup & Authority & Traces).
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [exact Same|].
  split; [exact Safe|]. split; [exact Setup|]. split; [exact Authority|].
  split; [exact Traces|]. apply validated_native_functions; [exact Valid|].
  now rewrite <- Same.
Qed.
