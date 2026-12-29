(** Before the machine can [[check]] an address, it has to find it.
    Sometimes it reads a saved pointer. Sometimes it computes the
    address itself. We follow both paths up to the point where the
    registers hold the pointer that the check will use.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import List ZArith.
From Nanofil Require Import Term Syntax Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Plan Abi Regs Compile Amd64Access Amd64CheckedSlice
  Amd64FlightGuard Amd64Compiled.
From Backend Require Fuse.
Import ListNotations.
Import InterpHull.P.I.RM.
Local Open Scope Z_scope.

(** To see how the machine obtains the pointer, we need the frame
    and the inputs to the instruction. If it also computes the
    address, we need a calculation we can follow and a temporary
    that holds the [[lower]] bound. *)
Definition setup_runs md outputs :=
  forall globals main args initial m fuel s0 cfg s,
    let ge := mkGenv md globals InterpRuntime.free in
    let fr := c_frame cfg in
    let f := fr_fn fr in
    let sy := module_symbols md in
    In (IFunc main) md -> call_frame main args = Some initial ->
    InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
    forall l rest j p q earlier side n rights al raw x need,
      let test := aligned_test p q earlier side n rights al in
      fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
      Validate.raw_access raw = Some (q,x,0,need) -> setjmp_func f = false ->
      exists index pl code ac b,
        nth_error md index = Some (IFunc f) /\ nth_error outputs index = Some [code] /\
        lower_function sy f = Some pl /\ function_code_allocated sy f pl = Some code /\
        Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
        In b (fn_blocks f) /\ b_label b = l /\
        at_access sy f pl code b side n rights al ac
          (guarded_choice ge cfg l (raw :: rest) j p q side n rights al ac x need).

Lemma setup_from_runs md outputs :
  Validate.valid md = Some true -> safe_runs md outputs -> setup_runs md outputs.
Proof.
  intros Valid Safe globals main args initial m fuel s0 cfg s ge fr f sy Main Call Ready Run
    l rest j p q earlier side n rights al raw x need test Clear At Raw Allocated.
  destruct (Safe globals main args initial m fuel s0 cfg s Main Call Ready Run) as [_ Locate].
  destruct (Locate l rest j p q earlier side n rights al raw x need Clear At Raw Allocated)
    as (index & pl & code & ac & Item & Lines & Lower & Emit & Select & _).
  assert (Md : checked_module md).
  { split; [exact Valid|].
    exact (checked_at_test md globals main args initial m fuel s0 cfg s
      l p q earlier side n rights al (raw :: rest) j Main Call Run At). }
  destruct (reached_guard_and_setup md globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need sy pl code
    Md Main Call Ready Run Clear At Raw Lower Emit) as (found & Choice & b & Block).
  rewrite Select in Choice. injection Choice as <-.
  exists index,pl,code,ac,b.
  exact (conj Item (conj Lines (conj Lower (conj Emit (conj Select Block))))).
Qed.

(** Both entry points give the same guarantees, including
    the absence of [[unchecked]] steps when the compiler
    accepts a plain module. *)
Theorem compiled_guards_and_setup mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs /\ setup_runs md outputs.
Proof.
  intros Entry Forced.
  destruct (compiled_guards _ _ _ _ Entry Forced) as (md & Final & Valid & Pieces & Safe).
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [exact Pieces|].
  exact (conj Safe (setup_from_runs _ _ Valid Safe)).
Qed.
