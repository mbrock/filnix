(** We start with the source IR before the compiler adds
    [[check|checks]]. We ask the compiler for the validated
    module and look up the exported function there. The
    original address and [[capability]] determine which
    executions return a byte and which trap before the store. *)

From Stdlib Require Import List String Bool ZArith Lia.
From Nanofil Require Import Term Maps Syntax Values Memory Validate Runtime Semantics.
From Backend Require Import Asm Plan Abi Layout Regs Checks Compile Amd64Compiled
  Amd64Word Amd64Machine Amd64AuditWorld Amd64AuditInterface Amd64AuditSafety
  Amd64ByteFamily Amd64ByteSource Amd64ByteIR Amd64ByteIRResult Amd64ByteIRCaller.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## Executing the validated module

    The lookup uses the source name of the function.
    Its only parameter is a pointer. The execution starts
    in the caller's memory and spends one unit of fuel at
    the entry to each block. *)

Definition byte_source_run source m p m' o :=
  exists md f fr t,
    final_module CMCombined source = Some md /\ valid md = Some true /\
    let ge := mkGenv md [] InterpRuntime.free in
    find_fn ge (TAtom "read_byte") = Some (Semantics.Defined f) /\
    call_frame f [WPtr p] = Some fr /\
    reachable ge (mkConfig fr [] m 2) t /\
    c_mem t = m' /\ Semantics.step ge t = Done o.

Theorem byte_source_run_iff n d m p m' o :
  0 <= d < 8 ->
  (byte_source_run (byte_source n d) m p m' o <-> byte_run n d m p m' o).
Proof.
  intro Range.
  assert (Entry : find_fn (byte_env n d) (TAtom "read_byte") =
    Some (Semantics.Defined (byte_function n d))) by reflexivity.
  split.
  - intros (md & f & fr & t & Build & Valid & Run).
    rewrite (byte_final _ _ Range) in Build. injection Build as <-.
    destruct Run as [Found Rest]. change (find_fn (byte_env n d) (TAtom "read_byte") = Some (Semantics.Defined f)) in Found.
    rewrite Entry in Found. injection Found as <-. now exists fr,t.
  - intros (fr & t & Run). exists (byte_ir n d),(byte_function n d),fr,t.
    split; [exact (byte_final _ _ Range)|]. split; [exact (byte_valid _ _ Range)|].
    exact (conj Entry Run).
Qed.

Theorem byte_source_returns n d m p :
  0 <= d < 8 -> objects_fit (m_regions m) ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some ok ->
  byte_source_run (byte_source n d) m p (byte_written n m p) (Ret (WInt (byte_value n d))).
Proof.
  intros Range Fit Grant. apply (byte_source_run_iff _ _ _ _ _ _ Range).
  exact (byte_success _ _ _ _ Range Fit Grant).
Qed.

Theorem byte_source_traps n d m p why :
  0 <= d < 8 -> 0 <= ptr_addr p < 2 ^ 64 ->
  access_res m (ptr_addr p) (ptr_cap p) 8 Write 1 = Some (RTrap why) ->
  byte_source_run (byte_source n d) m p m (Semantics.Trap why).
Proof.
  intros Range Address Denied. apply (byte_source_run_iff _ _ _ _ _ _ Range).
  exact (byte_trap _ _ _ _ _ Address Denied).
Qed.

(** ## The same caller at both interfaces

    The compiler derives the native entry contract from
    the typed function. For each caller that meets it we
    obtain the unique IR outcome and final memory. The
    machine safety proof applies to the emitted procedure
    under that same contract. *)

Theorem byte_source_result n d w m' o :
  0 <= d < 8 -> well_placed byte_bounds w ->
  (byte_source_run (byte_source n d) (objects w) (byte_argument w) m' o <->
    caller_result n d w m' o).
Proof.
  intros Range Layout. rewrite (byte_source_run_iff _ _ _ _ _ _ Range).
  exact (caller_result_iff _ _ _ _ _ Range Layout).
Qed.

Theorem byte_source_semantics n d :
  0 <= d < 8 ->
  exists ps spec,
    compile_allocated_checks CMCombined (byte_source n d) = Pieces ps /\
    force_pieces ps = Some [[byte_code n d]; []; [EmitModule.end_lines]] /\
    byte_interface n d = Some spec /\
    safe_entry (byte_sy n d) (byte_function n d) spec (byte_code n d) /\
    forall w, well_placed (bounds spec) w ->
      exists m' o, byte_source_run (byte_source n d) (objects w) (byte_argument w) m' o /\
        caller_result n d w m' o /\
        forall m'' o', byte_source_run (byte_source n d) (objects w) (byte_argument w) m'' o' ->
          m'' = m' /\ o' = o.
Proof.
  intro Range.
  destruct (byte_source_safe n d Range) as (ps & spec & Build & Emit & _ & _ & Spec & Safe).
  exists ps,spec. split; [exact Build|]. split; [exact Emit|].
  split; [exact Spec|]. split; [exact Safe|].
  pose proof (byte_caller n d Range) as Interface. rewrite Spec in Interface.
  injection Interface as Bounds _. rewrite Bounds.
  intros w Layout.
  destruct (caller_terminates n d w Range Layout) as (m' & o & Run & Result & Only).
  exists m',o. split; [now apply (byte_source_run_iff _ _ _ _ _ _ Range)|].
  split; [exact Result|]. intros m'' o' Finish.
  apply Only. now apply (byte_source_run_iff _ _ _ _ _ _ Range).
Qed.
