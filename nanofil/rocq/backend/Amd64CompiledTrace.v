(** A function can return to the same memory instruction
    many times. We fix its position in the compiler output
    and choose an occurrence in a finite trace. We can
    stop the trace long before a return. The theorem
    finds the state at the check on that particular visit.

    We can tell exactly which bytes an integer load, store or
    [[cas]] touched on that visit. We find the instruction that
    ran and the address it used. If the pointer and object header
    match the IR at the check, the IR permits the
    [[raw-access|raw access]] to each of those bytes.

    We follow IR executions in the interpreter's runtime, which never
    reuses an address. The [GIMSO] theorem in Gimso.v allows the heap
    allocator to reuse addresses. *)

From Stdlib Require Import List ZArith Bool.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics Walk Runtime Chain.
From Nanofil Require Validate.
From Backend Require Import Text Asm Plan Abi Layout Regs Checks Compile Amd64Word
  Amd64Machine Amd64IR Amd64Flow Amd64Access Amd64Guarded Amd64Gimso Amd64ReachedInteger
  Amd64CheckedSlice Amd64Compiled Amd64CompiledSetup Amd64CompiledAccess
  Amd64Procedure Amd64ProcedureFlow Amd64ProcedureCompiled
  Amd64ProcedureLoop Amd64LoopTrace Amd64LoopGuard Amd64LoopOperand Amd64LoopAccess.
From Backend Require Fuse.
Import InterpHull.P.I.RM.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ## The correspondence at the check

    To explain why the machine took a branch, we look back at
    the values it compared. It had already loaded the pointer
    when the check began. We assume the pointer and the object's
    header then agreed with the IR. *)

Definition matches_guard cfg p u a base c :=
  lookup p (fr_env (c_frame cfg)) = Some (WPtr (mkPtr a c)) /\
  get_reg S64 RAX u = a /\ get_reg S64 RCX u = base /\
  guard_input u (c_mem cfg) base c.

Definition advances_check ge cfg l rest j q a c :=
  step ge cfg =
    Next (at_code cfg l rest j (put q (WPtr (mkPtr a c)) (fr_env (c_frame cfg))) (c_mem cfg)).

Definition loop_site ge cfg l rest j p q side size rights al ac x need code :=
  let m := c_mem cfg in
  exists pre rc i post,
    let prefix := guard_lines (rc_cx rc) side size rights al in
    let body := rraw_access rc l (decimal i) ac in
    let first := List.length pre + List.length prefix in
    let pc := first + payload_offset rc ac in
    code = pre ++ prefix ++ body ++ post /\
    forall rt hs entry s tr,
      loop_trace rt hs entry code s tr ->
      (forall k out a base c,
        let start := guard_start k prefix in
        let u := at_event s tr start in
        let v := at_event s tr k in
        nth_error tr k = Some (Z.of_nat first,out) ->
        matches_guard cfg p u a base c ->
        List.length prefix <= k /\
        (exists r, nth_error tr start = Some (Z.of_nat (List.length pre),r)) /\
        get_reg S64 RAX v = a /\ get_reg S64 RCX v = base /\ bytes v = bytes u /\
        authorized m c x need v /\ advances_check ge cfg l rest j q a c) /\
      (forall n out z a base c,
        let start := guard_start (operand_tick n rc ac) prefix in
        let u := at_event s tr start in
        integer_payload ac = Some z ->
        nth_error tr n = Some (Z.of_nat pc,out) ->
        matches_guard cfg p u a base c ->
        n = start + List.length prefix + payload_offset rc ac /\
        checked_operand code pc rt (hs n pc) (at_event s tr n) out m a c z need
          (snd (Validate.access_size_align x)) /\
        advances_check ge cfg l rest j q a c).

Lemma trace_visits sy cfg pl code l side size rights al ac ge rest j p q x need raw :
  Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac ->
  Validate.raw_access raw = Some (q,x,0%Z,need) ->
  at_reached_access sy cfg pl code l side size rights al ac
    (guarded_site ge cfg l rest j p q side size rights al ac x need) ->
  loop_site ge cfg l rest j p q side size rights al ac x need code.
Proof.
  intros Selected Raw (b & Block & Label & pb & ei & rc & pre & post & Placed & Name &
    Allocated & Inst & Choice & Context & Homes & Lines & setup & i & Guard & Spec).
  exists (pre ++ setup),rc,i,post. intros prefix body first pc.
  assert (Piece : code = (pre ++ setup) ++ prefix ++ body ++ post).
  { rewrite Lines, Guard. now rewrite !app_assoc. }
  split; [exact Piece|].
  intros rt hs entry s tr Run. split.
  - intros k out a base c start u v Event (Ptr & A & B & Input).
    destruct (Spec rt (flags_from hs start (List.length (pre ++ setup))) u a base c
        Ptr A B Input) as [Checked NextIR].
    rewrite Piece in Run.
    destruct (visit_authorized rt hs entry (pre ++ setup) (rc_cx rc) side size rights al
      body post s tr k out _ _ _ _ _ _ _ Run Event Checked)
      as (Count & Seen & Pass & Address & Lower & Kept & Allowed).
    rewrite Pass in NextIR.
    exact (conj Count (conj Seen (conj Address (conj Lower (conj Kept (conj Allowed NextIR)))))).
  - intros n out z a base c start u Width Event (Ptr & A & B & Input).
    destruct (Spec rt (flags_from hs start (List.length (pre ++ setup))) u a base c
        Ptr A B Input) as [Checked NextIR].
    pose proof (selected_kind _ _ _ _ _ _ _ _ Selected Raw Width) as Kind.
    destruct (guarded_operand rt hs entry code s tr rc l (decimal i) ac z
      (pre ++ setup) post n out side size rights al _ _ _ _ _ _ _
      Width Kind Piece Run Event Checked) as (Count & Pass & Operand).
    rewrite Pass in NextIR. exact (conj Count (conj Operand NextIR)).
Qed.

(** ## Compiling and executing the function

    A loop can bring us back to the same access. We find its
    assembly by the function's position in the compiler output,
    regardless of which branch brought us here. An earlier IR
    step can justify skipping one comparison. *)

Definition trace_runs md outputs :=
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
    Validate.raw_access raw = Some (q,x,0%Z,need) -> setjmp_func f = false ->
    exists index pl code ac,
      nth_error md index = Some (IFunc f) /\ nth_error outputs index = Some [code] /\
      lower_function sy f = Some pl /\ function_code_allocated sy f pl = Some code /\
      Fuse.proven_access Fuse.Heap raw q (AtValue (Tmp p)) = Some ac /\
      procedure_site ge cfg l (raw :: rest) j p q side n rights al ac x need code /\
      loop_site ge cfg l (raw :: rest) j p q side n rights al ac x need code.

Lemma traces_from_runs md outputs :
  safe_runs md outputs -> trace_runs md outputs.
Proof.
  intro Safe.
  intros globals main args initial m fuel s0 cfg s l rest j
    p q earlier side n rights al raw x need ge fr f sy test Main Call Ready Run Clear At Raw Plain.
  destruct (Safe globals main args initial m fuel s0 cfg s Main Call Ready Run)
    as [_ Found].
  destruct (Found l rest j p q earlier side n rights al raw x need Clear At Raw Plain)
    as (index & pl & code & ac & Item & Piece & Lower & Emit & Selected & Guard).
  exists index,pl,code,ac. split; [exact Item|]. split; [exact Piece|].
  split; [exact Lower|]. split; [exact Emit|]. split; [exact Selected|].
  split.
  - eapply trace_site; eassumption.
  - eapply trace_visits; eassumption.
Qed.

Theorem compiled_traces mode source ps outputs :
  (compile_allocated_checks mode source = Pieces ps \/
    cc_allocated_checks mode source = Pieces ps) ->
  force_pieces ps = Some outputs ->
  exists md, final_module mode source = Some md /\
    Validate.valid md = Some true /\ ps = module_code_allocated md /\
    safe_runs md outputs /\ setup_runs md outputs /\ authorized_runs md outputs /\
    trace_runs md outputs.
Proof.
  intros Build Forced.
  destruct (compiled_accesses _ _ _ _ Build Forced)
    as (md & Final & Valid & Same & Safe & Setup & Authority).
  exists md. split; [exact Final|]. split; [exact Valid|]. split; [exact Same|].
  split; [exact Safe|]. split; [exact Setup|]. split; [exact Authority|].
  exact (traces_from_runs _ _ Safe).
Qed.
