(** Fil-C promises memory safety for any C program, including a
    wrong one. This file states that promise for the code nanofil
    emits and proves it from the theorems the campaign still owes.
    Each of those is a premise of [GIMSO], so the list of premises is
    the list of open work.

    The proof has two halves that meet at the located program of
    Located.v. Allocation shows that every located run is an IR run.
    Selection shows that every run of the emitted AMD64 is a located
    run, and that each memory operand the machine attempts is either
    in storage the compiled code owns or is authorized by a
    [[capability]] that the IR instruction at that point reads.

    The machine model below runs one compiled function with the
    runtime's helpers as contracts. A call from one compiled function
    to another needs a model of the whole file, which this statement
    leaves for later. *)

From Stdlib Require Import List String Bool ZArith Relations.
From Backend Require Import Asm Amd64Machine Amd64Flow Amd64Procedure Amd64ProcedureLoop
  Amd64LoopAttempt Amd64AuditDecode Amd64AuditEffect.
From Backend Require Amd64Step Abi Regs Amd64Compiled Amd64AuditCompiler.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Located LocatedAllocation.
From Backend Require LocatedCoverage.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ## What an access needs

    The IR performs a [[raw-access|raw access]] through a pointer or
    a [[proof]] that the instruction names as an operand. A machine
    operand in an object's payload is justified when one of those
    operands carries a capability that permits the bytes. *)

Definition access_through (e : env) (m : mem) (uses : list name)
    (p n : Z) (need : rights) : Prop :=
  exists q a c, In q uses /\ lookup q e = Some (WPtr (mkPtr a c)) /\
    access_res m p c n need 1 = Some (RVal tt).

(** ## The selection obligation

    Instruction selection has to relate each machine state to a
    located configuration. The relation is the proof's own invariant.
    The caller supplies the entry convention, the storage the code
    owns and the way the stopped machine represents the IR result
    and its final memory. *)

(** The processor can return or report a failed [[check]]. The IR
    has no stack overflow outcome, so the entry convention must
    provide enough stack. A missing machine step is not a stop. *)
Definition same_exit (why : procedure_exit) (o : outcome) : Prop :=
  match why, o with
  | Returned _, (Ret _ | Rets _ | RetVoid | RetData _) => True
  | AccessFailure, Trap _ => True
  | _, _ => False
  end.

Section Selection.

Context (ready : string -> func -> list word -> mem -> machine -> Prop)
        (owned : machine -> mem -> Z -> Z -> rights -> Prop)
        (result : procedure_exit -> machine -> outcome -> mem -> Prop)
        (rt : Amd64Flow.linkage) (hs : nat -> nat -> havoc)
        (ge : genv) (lo : layout) (code : list line).

(** A selection proof supplies a relation [sel_rep] between the
    entry state, a located configuration, a line number and the
    current machine state. The relation holds at entry, survives a
    label, and follows every instruction with zero or more located
    steps. At each instruction it accounts for the memory operand.
    The entry uses a negative fuel, which the IR never exhausts.

    This is partial correctness. A machine that runs forever need
    not match an infinite IR run. Once the machine stops, however,
    the located program must finish, even if it took no steps while
    the machine ran the body. *)
Record selected : Type := mkSelected {
  sel_rep : machine -> lconfig -> nat -> machine -> Prop;
  sel_entry : forall entry f xs m s pc,
    ready entry f xs m s -> label_pc code entry = Some pc ->
    exists fr st fuel,
      call_frame f xs = Some fr /\ fuel < 0 /\
      loaded (lo_place lo f) (fr_env fr) st /\
      sel_rep s (mkLConfig (placed fr st) [] m fuel) pc s;
  sel_label : forall s l pc u name,
    sel_rep s l pc u -> nth_error code pc = Some (Label (LSym name)) ->
    sel_rep s l (S pc) u;
  sel_step : forall s l tick pc u op suffix args dst v next,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Continue dst, v) ->
    next_pc code pc dst = Some next ->
    exists l', lreachable ge lo l l' /\ sel_rep s l' next v;
  sel_access : forall s l pc u op suffix args,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    exists o, audit_decode (Ins op suffix args) = Some o /\
      forall addr n need, touches o = Operand addr n need ->
        let p := Amd64Step.effective_address addr u in
        let lf := lc_frame l in
        owned s (lc_mem l) p n need \/
        access_through (view (lo_place lo (lf_fn lf)) (lf_store lf)) (lc_mem l)
                       (next_uses (lf_at lf)) p n need;
  sel_stop : forall s l tick pc u op suffix args why v,
    sel_rep s l pc u -> nth_error code pc = Some (Ins op suffix args) ->
    procedure_step rt (hs tick pc) (Ins op suffix args) u = Some (Stop why, v) ->
    exists last o, lreachable ge lo l last /\ lfinal ge lo last o /\
      same_exit why o /\ result why v o (lc_mem last)
}.

(** ## Composing the halves

    A machine run from a ready state stays related to a located run,
    by induction on the machine's steps. Allocation soundness turns
    the located run into an IR run. *)

Lemma arrives_located (sel : selected) entry f xs m s tick pc v :
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  exists fr st fuel l,
    call_frame f xs = Some fr /\ fuel < 0 /\ loaded (lo_place lo f) (fr_env fr) st /\
    lreachable ge lo (mkLConfig (placed fr st) [] m fuel) l /\
    sel_rep sel s l pc v.
Proof.
  intros Ready Run.
  induction Run as [pc Entry|n pc u name Prev IH At|n pc u op suffix args dst v next Prev IH At Go Next].
  - destruct (sel_entry sel _ _ _ _ _ _ Ready Entry) as (fr & st & fuel & Frame & Neg & Loaded & Rep).
    exists fr, st, fuel, (mkLConfig (placed fr st) [] m fuel).
    split; [exact Frame|]. split; [exact Neg|]. split; [exact Loaded|]. split; [apply rt_refl|exact Rep].
  - destruct IH as (fr & st & fuel & l & Frame & Neg & Loaded & Reach & Rep).
    exists fr, st, fuel, l.
    split; [exact Frame|]. split; [exact Neg|]. split; [exact Loaded|]. split; [exact Reach|].
    exact (sel_label sel _ _ _ _ _ Rep At).
  - destruct IH as (fr & st & fuel & l & Frame & Neg & Loaded & Reach & Rep).
    destruct (sel_step sel _ _ _ _ _ _ _ _ _ _ _ Rep At Go Next) as (l' & More & Rep').
    exists fr, st, fuel, l'.
    split; [exact Frame|]. split; [exact Neg|]. split; [exact Loaded|]. split; [|exact Rep'].
    exact (rt_trans _ _ _ _ _ Reach More).
Qed.

(** Every state the machine reaches represents a configuration that
    the IR reaches from the same call. *)
Theorem machine_refines (sel : selected) md entry f xs m s tick pc v :
  allocation_sound md lo -> ge_module ge = md -> In (IFunc f) md ->
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  exists fr fuel c l,
    call_frame f xs = Some fr /\
    reachable ge (mkConfig fr [] m fuel) c /\
    matches lo c l /\ sel_rep sel s l pc v.
Proof.
  intros Sound Module Member Ready Run.
  destruct (arrives_located sel _ _ _ _ _ _ _ _ Ready Run)
    as (fr & st & fuel & l & Frame & _ & Loaded & Reach & Rep).
  assert (Start : starts lo f xs m fuel (mkConfig fr [] m fuel)
                    (mkLConfig (placed fr st) [] m fuel)).
  { exists fr, st. split; [exact Frame|]. split; [exact Loaded|]. split; reflexivity. }
  destruct (Sound ge f xs m fuel _ _ Module Member Start l Reach) as (c & IR & Match & _).
  exists fr, fuel, c, l. split; [exact Frame|]. split; [exact IR|]. split; [exact Match|exact Rep].
Qed.

(** Every memory operand the machine attempts is in storage the code
    owns, or the IR instruction at that point reads a capability that
    permits it. The attempt counts even when the instruction would
    fault. *)
Theorem attempts_authorized (sel : selected) md entry f xs m s tick pc v op suffix args :
  allocation_sound md lo -> ge_module ge = md -> In (IFunc f) md ->
  ready entry f xs m s ->
  arrives rt hs entry code s tick pc v ->
  nth_error code pc = Some (Ins op suffix args) ->
  exists fr fuel c,
    call_frame f xs = Some fr /\
    reachable ge (mkConfig fr [] m fuel) c /\
    exists o, audit_decode (Ins op suffix args) = Some o /\
      forall addr n need, touches o = Operand addr n need ->
        let p := Amd64Step.effective_address addr v in
        owned s (c_mem c) p n need \/
        access_through (fr_env (c_frame c)) (c_mem c)
                       (next_uses (fr_at (c_frame c))) p n need.
Proof.
  intros Sound Module Member Ready Run At.
  destruct (machine_refines sel _ _ _ _ _ _ _ _ _ Sound Module Member Ready Run)
    as (fr & fuel & c & l & Frame & IR & Match & Rep).
  exists fr, fuel, c. split; [exact Frame|]. split; [exact IR|].
  destruct (sel_access sel _ _ _ _ _ _ _ Rep At) as (o & Decode & Operands).
  exists o. split; [exact Decode|]. intros addr n need Touch p.
  destruct Match as ((_ & _ & _ & Point) & _ & Mem & _ & Reads).
  destruct (Operands addr n need Touch) as [Own|(q & a & cap & Used & Value & Allowed)].
  - left. rewrite Mem. exact Own.
  - right. exists q, a, cap. rewrite Mem, Point.
    split; [exact Used|]. split; [|exact Allowed].
    rewrite <- (Reads _ q (loses_same _ _) Used). exact Value.
Qed.

End Selection.

(** ## The words of the theorem

    [[gimso|GIMSO]] is a statement about a C function that some caller
    invokes in a running process. The definitions in this section name
    the things that statement talks about: the program and its
    assembly, the call, the states that the processor and the IR reach
    from that call, and a memory access with the [[capability]] that
    permits it. Each definition is short, so that the theorem below
    can be read without the machinery of its proof. *)

(** A program is [validated] when the [[validator]] accepts it. Every
    program that [[pizlonate|pizlonation]] and the check passes
    produce is validated, whatever C source it came from. *)
Definition validated (program : module) : Prop :=
  Validate.valid program = Some true.

(** The backend [compiles_to_amd64] a program to the lines of AMD64 assembly
    that it prints. *)
Definition compiles_to_amd64 (program : module) (assembly : list line) : Prop :=
  exists outputs,
    Amd64Compiled.force_pieces (Regs.module_code_allocated program) = Some outputs /\
    assembly = Amd64AuditCompiler.output_lines outputs.

(** An environment places the globals of a program in memory. *)
Definition environment_of (program : module) (environment : genv) : Prop :=
  ge_module environment = program.

(** A call has two descriptions of one moment. The IR sees a function,
    its arguments and the memory. The processor sees the label it
    jumps to and the contents of its registers and memory. *)
Record function_call : Type := mkFunctionCall {
  call_label : string;
  call_function : func;
  call_arguments : list word;
  call_memory : mem;
  call_machine : machine
}.

(** A memory access is a range of bytes and what the instruction does
    to them. *)
Record memory_access : Type := mkMemoryAccess {
  access_address : Z;
  access_size : Z;
  access_rights : rights
}.

(** The processor [amd64_reaches] a line of the assembly in some state
    when it can arrive there from the call by executing instructions.
    The runtime's helpers may leave anything they like in the
    registers that the calling convention lets them destroy. *)
Definition amd64_reaches (runtime : Amd64Flow.linkage) (assembly : list line)
    (call : function_call) (pc : nat) (state : machine) : Prop :=
  exists clobbers tick,
    arrives runtime clobbers (call_label call) assembly (call_machine call) tick pc state.

(** The last instruction runs with the same choices of undefined
    flags as the prefix. The caller observes the state after it. *)
Definition amd64_stops runtime assembly (call : function_call) why state :=
  exists clobbers tick pc u op suffix args,
    arrives runtime clobbers (call_label call) assembly (call_machine call) tick pc u /\
    nth_error assembly pc = Some (Ins op suffix args) /\
    procedure_step runtime (clobbers tick pc) (Ins op suffix args) u = Some (Stop why, state).

(** A finished call records the memory at the final IR configuration.
    Negative fuel lets the call run without a block limit. *)
Definition ir_finishes environment (call : function_call) o m :=
  exists frame fuel ir,
    call_frame (call_function call) (call_arguments call) = Some frame /\ fuel < 0 /\
    reachable environment (mkConfig frame [] (call_memory call) fuel) ir /\
    final environment ir o /\ c_mem ir = m.

(** The instruction at a line is [recognised] when the audit knows
    which memory it touches. *)
Definition recognised (assembly : list line) (pc : nat) : Prop :=
  forall op suffix args, nth_error assembly pc = Some (Ins op suffix args) ->
    exists effect, audit_decode (Ins op suffix args) = Some effect.

(** The instruction at a line [amd64_attempts] an access when its memory
    operand names those bytes in the current state. The attempt
    counts even when the instruction would fault. *)
Definition amd64_attempts (assembly : list line) (pc : nat) (state : machine)
    (access : memory_access) : Prop :=
  exists op suffix args effect operand,
    nth_error assembly pc = Some (Ins op suffix args) /\
    audit_decode (Ins op suffix args) = Some effect /\
    touches effect = Operand operand (access_size access) (access_rights access) /\
    access_address access = Amd64Step.effective_address operand state.

(** The IR [ir_reaches] a configuration when its own semantics steps
    there from the same call. *)
Definition ir_reaches (environment : genv) (call : function_call) (ir : config) : Prop :=
  exists frame fuel,
    call_frame (call_function call) (call_arguments call) = Some frame /\
    reachable environment (mkConfig frame [] (call_memory call) fuel) ir.

(** A [[capability]] permits an access when the instruction that the
    IR is about to execute reads a pointer whose capability grants
    those bytes with those rights. *)
Definition capability_permits (ir : config) (access : memory_access) : Prop :=
  access_through (fr_env (c_frame ir)) (c_mem ir) (next_uses (fr_at (c_frame ir)))
                 (access_address access) (access_size access) (access_rights access).

(** ## Garbage in, memory safety out

    The theorem takes validated IR. The earlier theorems
    [PizlonateProof.pizlonate_module_valid] and
    [ChecksProof.checks_module_preserves_valid] produce validated IR
    from any well-formed input in every check mode, so the C source
    and the optimizer are outside the premises.

    Five notions are parameters, because the campaign has not fixed
    them yet. The set [covered] holds the programs the proof has
    reached, and the work is to widen it to every program the backend
    compiles. A runtime is [honest] when its helpers keep their
    contracts. A call is [ready] when the caller followed the Fil-C
    calling convention. The compiled code [owned] some bytes without
    needing a capability: its stack frame, the thread record, the
    object headers and the shadow words. The relation [result] says
    how the final registers and bytes encode the IR outcome and memory. *)

Section Gimso.

Context (covered : module -> Prop)
        (honest : Amd64Flow.linkage -> Prop)
        (ready : module -> string -> func -> list word -> mem -> machine -> Prop)
        (owned : machine -> mem -> Z -> Z -> rights -> Prop)
        (result : procedure_exit -> machine -> outcome -> mem -> Prop).

(** A call is [prepared] when it names a function of the program and
    the caller made the processor ready for it. *)
Definition prepared (program : module) (call : function_call) : Prop :=
  In (IFunc (call_function call)) program /\
  ready program (call_label call) (call_function call) (call_arguments call)
        (call_memory call) (call_machine call).

(** The compiled code [owns] an access when the bytes lie in storage
    that belongs to the code itself at this point of the run. *)
Definition owns (call : function_call) (ir : config) (access : memory_access) : Prop :=
  owned (call_machine call) (c_mem ir)
        (access_address access) (access_size access) (access_rights access).

Let layout_of program := allocated_layout (Abi.module_symbols program).

(** Two hypotheses are the open work. The first is that the backend
    produces assembly for every covered program. The second is
    selection, stated below. *)
Hypothesis backend_total : forall program,
  validated program -> covered program ->
  exists assembly, compiles_to_amd64 program assembly.

(** Allocation is proved for programs that the backend's allocator
    checks one plan instruction at a time and whose reads the backend
    keeps. Calls and the [[getter|getters]] of globals are inside
    that fragment. Stack locals, variadic arguments and `setjmp` are
    still outside it. This hypothesis only bounds the covered set by
    that fragment. *)
Hypothesis covered_allocates : forall program,
  covered program -> plain_module program /\ no_dropped_reads program.

(** The compiler's homes are a sound allocation for every covered
    program. [LocatedCoverage.allocated_sound] proves it from the
    register allocator's own checks and the layout of the frame. *)
Lemma allocation : forall program,
  validated program -> covered program -> allocation_sound program (layout_of program).
Proof.
  intros program Valid Covered.
  destruct (covered_allocates program Covered) as (Plain & Reads).
  exact (LocatedCoverage.allocated_sound program Valid Plain Reads).
Qed.

(** The emitted lines implement the located program under a runtime
    that keeps its contracts. *)
Hypothesis selection : forall program assembly runtime clobbers environment,
  validated program -> covered program -> compiles_to_amd64 program assembly ->
  environment_of program environment -> honest runtime ->
  inhabited (selected (ready program) owned result runtime clobbers environment
                      (layout_of program) assembly).

(** AMD64 assembly is [memory_safe] for a program when no run of it
    reaches an access that nothing justifies. Let an honest runtime and a
    prepared call run the assembly to any line. Then the IR reaches a
    configuration from the same call such that every access the
    processor attempts at that line is in storage the code owns, or
    is permitted by a capability that the IR instruction reads. *)
Definition memory_safe (program : module) (assembly : list line) : Prop :=
  forall runtime environment call pc state,
    honest runtime -> environment_of program environment -> prepared program call ->
    amd64_reaches runtime assembly call pc state ->
    recognised assembly pc /\
    exists ir, ir_reaches environment call ir /\
      forall access, amd64_attempts assembly pc state access ->
        owns call ir access \/ capability_permits ir access.

(** Garbage in, memory safety out. Take any validated program,
    however wrong its C source was. The backend compiles it to AMD64
    assembly, and that assembly is memory safe. *)
Theorem GIMSO : forall program,
  validated program -> covered program ->
  exists assembly, compiles_to_amd64 program assembly /\ memory_safe program assembly.
Proof.
  intros program Valid Covered.
  destruct (backend_total program Valid Covered) as (assembly & Built).
  exists assembly. split; [exact Built|].
  intros runtime environment call pc state Honest Module (Member & Ready) (clobbers & tick & Run).
  destruct (selection program assembly runtime clobbers environment
              Valid Covered Built Module Honest) as [sel].
  pose proof (attempts_authorized (ready program) owned result runtime clobbers environment
                (layout_of program) assembly sel program
                (call_label call) (call_function call) (call_arguments call)
                (call_memory call) (call_machine call) tick pc state) as Authorized.
  split.
  - intros op suffix args At.
    destruct (Authorized op suffix args (allocation program Valid Covered)
                Module Member Ready Run At) as (_ & _ & _ & _ & _ & effect & Decode & _).
    exists effect. exact Decode.
  - destruct (machine_refines (ready program) owned result runtime clobbers environment
                (layout_of program) assembly sel program
                (call_label call) (call_function call) (call_arguments call)
                (call_memory call) (call_machine call) tick pc state
                (allocation program Valid Covered) Module Member Ready Run)
      as (frame & fuel & ir & l & Frame & Reach & Match & Rep).
    exists ir. split; [exists frame, fuel; split; [exact Frame|exact Reach]|].
    intros access (op & suffix & args & effect & operand & At & Decode & Touch & Address).
    destruct (sel_access _ _ _ _ _ _ _ _ sel _ _ _ _ _ _ _ Rep At)
      as (effect' & Decode' & Operands).
    rewrite Decode in Decode'. injection Decode' as <-.
    destruct Match as ((_ & _ & _ & Point) & _ & Mem & _ & Reads).
    unfold owns, capability_permits. rewrite Address.
    destruct (Operands _ _ _ Touch) as [Own|(q & a & cap & Used & Value & Allowed)].
    + left. rewrite Mem. exact Own.
    + right. exists q, a, cap. rewrite Mem, Point.
      split; [exact Used|]. split; [|exact Allowed].
      rewrite <- (Reads _ q (loses_same _ _) Used). exact Value.
Qed.

(** Assembly preserves outcomes when each stop from a prepared call
    represents a possible finish of that same call in the IR. *)
Definition preserves_outcomes program assembly :=
  forall runtime environment call why state,
    honest runtime -> environment_of program environment -> prepared program call ->
    amd64_stops runtime assembly call why state ->
    exists o m, ir_finishes environment call o m /\ same_exit why o /\ result why state o m.

Theorem partial_correctness : forall program assembly,
  validated program -> covered program -> compiles_to_amd64 program assembly ->
  preserves_outcomes program assembly.
Proof.
  intros program assembly Valid Covered Built runtime environment call why state Honest Module
    (Member & Ready) (hs & tick & pc & u & op & suffix & args & Run & At & StopAt).
  destruct (selection program assembly runtime hs environment Valid Covered Built Module Honest) as [sel].
  destruct (arrives_located _ _ _ _ _ _ _ _ sel _ _ _ _ _ _ _ _ Ready Run)
    as (fr & st & fuel & l & Frame & Neg & Loaded & Prefix & Rep).
  destruct (sel_stop _ _ _ _ _ _ _ _ sel _ _ tick _ _ _ _ _ _ _ Rep At StopAt)
    as (last & o & Tail & Done & Exit & Result).
  assert (Start : starts (layout_of program) (call_function call) (call_arguments call)
    (call_memory call) fuel (mkConfig fr [] (call_memory call) fuel)
    (mkLConfig (placed fr st) [] (call_memory call) fuel)).
  { exists fr, st. split; [exact Frame|]. split; [exact Loaded|]. split; reflexivity. }
  destruct (allocation program Valid Covered environment _ _ _ _ _ _ Module Member Start last
    (rt_trans _ _ _ _ _ Prefix Tail)) as (ir & Reach & (_ & _ & Mem & _) & Finish).
  exists o, (lc_mem last). split; [|now split]. exists fr, fuel, ir.
  split; [exact Frame|]. split; [exact Neg|]. split; [exact Reach|].
  split; [exact (Finish _ Done)|exact Mem].
Qed.

End Gimso.
