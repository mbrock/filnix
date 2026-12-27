(** We connect a check reached in the final IR to the trace
    of a complete call in the emitted assembly. The procedure
    runner starts at the entry label. We recover the states
    before the guard and before the raw access from its trace.

    The theorem still requires a matching pointer and header
    at the guard. If the machine executes the start of the
    access, we prove permission for the operand at the actual
    address and the corresponding IR step. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout Regs Checks Compile Amd64Word
  Amd64Machine Amd64IR Amd64Flow Amd64Access Amd64Guarded Amd64Gimso Amd64ReachedInteger
  Amd64CheckedSlice Amd64Compiled Amd64CompiledSetup Amd64CompiledAccess
  Amd64Procedure Amd64ProcedureFlow Amd64ProcedureGuard.
From Backend Require Fuse.
Import InterpHull.P.I.RM.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## The cut in the trace

    The allocator can fold address arithmetic into the check
    or load the two words separately. We put the cut after that
    setup, at the guard's first instruction. *)

Definition procedure_site ge cfg l rest j p q side n rights al ac x need code :=
  let fr := c_frame cfg in
  let m := c_mem cfg in
  exists pre rc i post,
    let prefix := guard_lines (rc_cx rc) side n rights al in
    let body := rraw_access rc l (decimal i) ac in
    let start := past 0 pre in
    let first := past start prefix in
    code = pre ++ prefix ++ body ++ post /\
    forall rt hs entry s why t tr a base c,
      let u := before_line start s tr in
      let v := before_line first s tr in
      run_procedure rt hs entry code s = Some (why,t,tr) ->
      lookup p (fr_env fr) = Some (WPtr (mkPtr a c)) ->
      get_reg S64 RAX u = a -> get_reg S64 RCX u = base ->
      guard_input u m base c ->
      guard_result prefix body start s tr m a base c n rights al x need /\
      (entered_raw first body tr ->
        get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\
        bytes v = bytes u /\ authorized m c x need v /\
        step ge cfg =
          Next (at_code cfg l rest j (put q (WPtr (mkPtr a c)) (fr_env fr)) m)).

Lemma trace_site sy cfg pl code l side n rights al ac ge rest j p q x need :
  at_reached_access sy cfg pl code l side n rights al ac
    (guarded_site ge cfg l rest j p q side n rights al ac x need) ->
  procedure_site ge cfg l rest j p q side n rights al ac x need code.
Proof.
  intros (b & Block & Label & pb & ei & rc & pre & post & Placed & Name &
    Allocated & Inst & Choice & Context & Homes & Lines & setup & i & Guard & Spec).
  exists (pre ++ setup),rc,i,post. intros prefix body start first.
  assert (Piece : code = (pre ++ setup) ++ prefix ++ body ++ post).
  { rewrite Lines, Guard. now rewrite !app_assoc. }
  split; [exact Piece|].
  intros rt hs entry s why t tr a base c u v Run Ptr A B Input.
  destruct (Spec rt (advance hs (pre ++ setup)) u a base c Ptr A B Input)
    as [Checked NextIR].
  rewrite Piece in Run.
  pose proof (guarded_trace rt hs entry (pre ++ setup) prefix body post s why t tr
    _ _ _ _ _ _ _ _ _ _ (guard_no_labels _ _ _ _ _) (shared_guard _ _ _ _ _) Checked Run)
    as Outcome.
  split; [exact Outcome|]. intro Entered.
  destruct (raw_entry_authorized _ _ _ _ _ _ _ _ _ _ _ _ _ _ Outcome Entered)
    as (Pass & Address & Lower & Kept & Allowed).
  rewrite Pass in NextIR. exact (conj Address (conj Lower (conj Kept (conj Allowed NextIR)))).
Qed.

(** ## Compiling the module

    The result applies to either register-allocating entry
    point and any choice of check optimization. It uses the
    execution history of the IR to justify half checks. The
    assembly run can start with any state for which the
    correspondence at the guard can be established. *)

Definition procedure_runs md outputs :=
  forall globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need,
    let ge := mkGenv md globals InterpRuntime.free in
    let fr := c_frame cfg in
    let f := fr_fn fr in
    let sy := module_symbols md in
    let test := aligned_test p q earlier side n rights al in
    In (IFunc main) md -> call_frame main args = Some initial ->
    InterpRuntime.ready s0 m -> mreachable ge (mkConfig initial [] m fuel,s0) (cfg,s) ->
    fr_doomed fr = None -> fr_at fr = Exec l (test :: raw :: rest) j ->
    Validate.raw_access raw = Some (q,x,0,need) -> setjmp_func f = false ->
    exists index pl code ac,
      nth_error md index = Some (IFunc f) /\ nth_error outputs index = Some [code] /\
      lower_function sy f = Some pl /\ function_code_allocated sy f pl = Some code /\
      Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
      procedure_site ge cfg l (raw :: rest) j p q side n rights al ac x need code.

Lemma safe_procedures md outputs :
  safe_runs md outputs -> procedure_runs md outputs.
Proof.
  intros Safe globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need ge fr f sy test Main Call Ready Run Clear At Raw Plain.
  destruct (Safe globals main args initial m fuel s0 cfg s Main Call Ready Run)
    as [_ Found].
  destruct (Found l rest j p q earlier side n rights al raw x need Clear At Raw Plain)
    as (index & pl & code & ac & Item & Piece & Lower & Emit & Selected & Guard).
  exists index,pl,code,ac. split; [exact Item|]. split; [exact Piece|].
  split; [exact Lower|]. split; [exact Emit|]. split; [exact Selected|].
  eapply trace_site; eassumption.
Qed.

Theorem compiled_procedures mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs /\ setup_runs md outputs /\ authorized_runs md outputs /\
    procedure_runs md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_accesses _ _ _ _ Build Forced)
    as (md & Final & Valid & Same & Safe & Setup & Authority).
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [exact Same|].
  split; [exact Safe|]. split; [exact Setup|]. split; [exact Authority|].
  exact (safe_procedures md outputs Safe).
Qed.
