(** We take an arbitrary raw memory access reached in the
    final IR. We recover permission for its operand and the
    instructions that implement it in the compiler's output.
    The [[validator]] can justify the access with an adjacent
    check or with evidence from earlier in the run.

    Finding the code does not tell us whether it can run. The
    machine must arrive with the right frame and heap. The proofs
    for the guard and the access say what each one needs.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Validate
  Walk Runtime Chain.
From Backend Require Import Asm Plan Abi Layout EmitInst Emit Regs Checks Compile
  Amd64ReusePosition Amd64ReusedEvidence Amd64PairedLines Amd64Compiled
  Amd64CompiledSetup Amd64RawAuthority.
From Backend Require Fuse.
Import InterpHull.P.I.RM.
Import ListNotations.
Local Open Scope list_scope.

(** ## Functions with a nonlocal return

    A function that calls setjmp keeps its values on the stack.
    The compiler emits the instructions in block order. Each
    block starts with a label and numbers its instructions from
    zero. *)

Local Lemma stack_instructions cx l idx ins pi :
  In pi ins ->
  exists pre post k, insts_lines cx l idx ins = pre ++ inst_lines cx l k pi ++ post.
Proof.
  revert idx. induction ins as [|i rest IH]; intros idx Member; [contradiction|].
  cbn [insts_lines]. destruct Member as [->|Later].
  - exists [],(insts_lines cx l (idx+1) rest),idx. reflexivity.
  - destruct (IH (idx+1)%Z Later) as (pre & post & k & More).
    exists (inst_lines cx l idx i ++ pre),post,k. rewrite More, app_assoc. reflexivity.
Qed.

Local Definition segment (inner outer : list line) :=
  exists pre post, outer = pre ++ inner ++ post.

Local Lemma segment_left inner left right :
  segment inner left -> segment inner (left ++ right).
Proof.
  intros (pre & post & Eq). exists pre,(post ++ right).
  now rewrite Eq, !app_assoc.
Qed.

Local Lemma segment_right inner left right :
  segment inner right -> segment inner (left ++ right).
Proof.
  intros (pre & post & Eq). exists (left ++ pre),post.
  now rewrite Eq, app_assoc.
Qed.

Definition stack_lines pl code b fi :=
  exists pb k pre post,
    In pb (pl_blocks pl) /\ pb_label pb = b_label b /\
    In (PInst fi) (pb_insts pb) /\
    code = pre ++ inst_lines (plan_ctx pl) (b_label b) k (PInst fi) ++ post.

Lemma stack_instruction pl b pb fi :
  In pb (pl_blocks pl) -> pb_label pb = b_label b ->
  In (PInst fi) (pb_insts pb) ->
  stack_lines pl (function_code false pl) b fi.
Proof.
  intros Member Label Inst.
  destruct (stack_instructions (plan_ctx pl) (pb_label pb) 0%Z _ _ Inst)
    as (pre & post & k & Body).
  destruct (in_split _ _ Member) as (before & after & Blocks).
  assert (Placed : segment (inst_lines (plan_ctx pl) (b_label b) k (PInst fi))
    (function_code false pl)).
  { unfold function_code. cbv zeta.
    do 4 apply segment_right. apply segment_left.
    unfold blocks_lines. rewrite Blocks, flat_map_app. apply segment_right.
    cbn [flat_map]. apply segment_left. unfold block_lines. rewrite <- Label.
    apply (segment_right _ [_]). apply segment_left. now exists pre,post. }
  destruct Placed as (left & right & Eq).
  exists pb,k,left,right. exact (conj Member (conj Label (conj Inst Eq))).
Qed.

(** ## Two ways to justify a raw access

    A paired access shares its instruction with the check. It
    adds no displacement to the checked address. A reused
    access has its own instruction and can apply a signed
    displacement to a pointer from an earlier check. *)

Definition paired_in_code f pl code b test raw q :=
  if setjmp_func f then
    exists c ac, paired_access test raw q c ac /\
      stack_lines pl code b (FFused c ac)
  else paired_lines f pl code b test raw q.

Definition reused_in_code f pl code b raw q v :=
  if setjmp_func f then
    exists ac, Fuse.proven_access Fuse.Heap raw q (AtValue v) = Some ac /\
      stack_lines pl code b (FReused ac)
  else reused_lines f pl code b raw q v.

Definition raw_in_code ge fr m pl code b k raw q x off need :=
  exists v pp, raw_permission ge fr m q x off need v pp /\
    match pending_check (b_insts b) k with
    | Some test => off = 0%Z /\ paired_in_code (fr_fn fr) pl code b test raw q
    | None => reuse_evidence m pp raw q /\ reused_in_code (fr_fn fr) pl code b raw q v
    end.

Lemma access_in_function sy md ge fr m pl code b k raw rest q x off need :
  let f := fr_fn fr in
  checked_module md -> In (IFunc f) md -> In b (fn_blocks f) ->
  skipn k (b_insts b) = raw :: rest ->
  Validate.raw_access raw = Some (q,x,off,need) ->
  authorized_position ge md fr m b k raw q x off need ->
  lower_function sy f = Some pl ->
  (if setjmp_func f then Some (function_code false pl) else function_code_allocated sy f pl)
    = Some code ->
  raw_in_code ge fr m pl code b k raw q x off need.
Proof.
  intros f Md Fn Block Here Raw (v & pp & Permit & Authority) Lower Emit.
  exists v,pp. split; [exact Permit|].
  destruct (pending_check (b_insts b) k) as [test|] eqn:Pending.
  - unfold paired_in_code. fold f.
    destruct (setjmp_func f).
    + injection Emit as <-.
      destruct (paired_plan_from_position sy md f pl b k raw rest q x off need test
        Md Fn Block Here Pending Raw Lower) as (pb & c & ac & Plan & Label & Inst & Pair).
      split; [exact (paired_access_zero _ _ _ _ _ _ _ _ Raw Pair)|].
      exists c,ac. exact (conj Pair (stack_instruction _ _ _ _ Plan Label Inst)).
    + pose proof (paired_lines_from_position sy md f pl code b k raw rest q x off need test
        Md Fn Block Here Pending Raw Lower Emit) as Lines.
      exact (conj (paired_zero _ _ _ _ _ _ _ _ _ _ Raw Lines) Lines).
  - destruct Authority as (Evidence & Placement & Lines).
    split; [exact Evidence|]. unfold reused_in_code. fold f.
    destruct (setjmp_func f).
    + injection Emit as <-.
      destruct (Placement sy pl Lower) as (pb & ac & Plan & Label & Inst & Access).
      exists ac. exact (conj Access (stack_instruction _ _ _ _ Plan Label Inst)).
    + exact (Lines sy pl code Lower Emit).
Qed.

(** ## From a compiler entry point to each reached access

    A successful build fixes the IR module and the output
    pieces before we choose an execution. The caller needs
    no information about the compiler's choice of check or
    whether the function uses registers or the stack. *)

Definition authorized_runs md outputs :=
  forall globals main args initial m fuel s0 cfg s,
    let ge := mkGenv md globals InterpRuntime.free in
    let fr := c_frame cfg in
    let f := fr_fn fr in
    In (IFunc main) md -> call_frame main args = Some initial ->
    InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
    forall l raw rest j q x off need,
      fr_doomed fr = None -> fr_at fr = Exec l (raw :: rest) j ->
      Validate.raw_access raw = Some (q,x,off,need) ->
      exists index pl code b k,
        nth_error md index = Some (IFunc f) /\ nth_error outputs index = Some [code] /\
        lower_function (module_symbols md) f = Some pl /\
        (if setjmp_func f then Some (function_code false pl)
         else function_code_allocated (module_symbols md) f pl) = Some code /\
        In b (fn_blocks f) /\ b_label b = l /\ skipn k (b_insts b) = raw :: rest /\
        b_jump b = j /\ raw_in_code ge fr (c_mem cfg) pl code b k raw q x off need.

Theorem validated_accesses md outputs :
  Validate.valid md = Some true ->
  force_pieces (module_code_allocated md) = Some outputs ->
  authorized_runs md outputs.
Proof.
  intros Valid Forced globals main args initial m fuel s0 cfg s ge fr f Main Call Ready Run
    l raw rest j q x off need Clear At Raw.
  destruct (reached_raw_permission md globals main args initial m fuel s0 cfg s
    l raw rest j q x off need Valid Main Call Ready Run Clear At Raw)
    as (Md & Fn & b & k & Block & Label & Here & Jump & Permission).
  destruct (In_nth_error _ _ Fn) as [index Item].
  destruct (emitted_function_piece _ _ _ _ Forced Item) as (pl & code & Lower & Emit & Lines).
  exists index,pl,code,b,k.
  split; [exact Item|]. split; [exact Lines|]. split; [exact Lower|]. split; [exact Emit|].
  split; [exact Block|]. split; [exact Label|]. split; [exact Here|]. split; [exact Jump|].
  exact (access_in_function (module_symbols md) md ge fr (c_mem cfg) pl code b k raw rest q x off need
    Md Fn Block Here Raw Permission Lower Emit).
Qed.

(** What can we conclude about a single compilation? The validator
    rules out [[unchecked]] steps. Each guard we cover follows the
    IR decision when it gets the inputs it expects. If the frame
    has no pending trap, each raw access we reach has permission
    for the bytes it touches. *)
Theorem compiled_accesses mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs /\ setup_runs md outputs /\ authorized_runs md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_guards_and_setup _ _ _ _ Build Forced)
    as (md & Final & Valid & -> & Safe & Setup).
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [reflexivity|].
  exact (conj Safe (conj Setup (validated_accesses _ _ Valid Forced))).
Qed.
