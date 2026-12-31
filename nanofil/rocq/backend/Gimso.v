(** Fil-C promises memory safety for any C program, including a
    wrong one. This file states that promise for the code nanofil
    emits and proves it from the theorems the campaign still owes.
    Each of those is a premise of [GIMSO], so the list of premises is
    the list of open work.

    Where does the processor get permission to touch memory? The
    compiled code owns some storage, such as its stack slots. For
    other accesses the proof must find a [[capability]] in the IR.
    A variadic function can read its fixed arguments from a read-only
    [[snapshot]]. To read the next argument, [VaArg] uses the capability
    stored beside the cursor.

    How do we find the IR instruction behind a memory access? We
    first follow the processor with a program that keeps values in
    registers and stack slots. We then match those values to the
    variables in the original IR program.

    The processor runs the whole assembly file. A direct call to a
    compiled fast entry saves the return address on the stack, and
    the callee returns to the address it reads back. The model uses
    contracts for runtime helpers. Selection handles a data [[getter]]
    when both cache words are present. It still needs proofs for cold
    getters, indirect calls and generic entries. *)

From Stdlib Require Import List ZArith Relations PeanoNat.
From Backend Require Import Asm Amd64Word Amd64Memory Amd64Machine Amd64Flow
  Amd64Procedure Amd64Labels Amd64File SelectFile.
From Backend Require Export SelectTerms.
From Backend Require Abi Regs Layout EmitData Amd64Checks Amd64Compiled Amd64AuditCompiler.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Import Located LocatedAllocation.
From Backend Require LinkedIR OpenIR OpenLocated LocatedMemory SelectTotal SelectNames.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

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

(** The backend must produce the assembly lines, and each symbolic
    label must be unique. An assembler rejects a file that defines
    the same symbolic label twice. *)
Definition compiles_to_amd64 (program : module) (assembly : list line) : Prop :=
  exists outputs,
    Amd64Compiled.force_pieces (Regs.module_code_allocated program) = Some outputs /\
    assembly = Amd64AuditCompiler.output_lines outputs /\ unique_labels assembly = true.

(** The IR uses 64-bit addresses. Freeing an object must preserve
    the byte bounds that the next instruction relies on. *)
Definition program_environment (program : module) (environment : genv) : Prop :=
  ge_module environment = program /\ LocatedMemory.canonical_environment environment.

(** A direct call can name its callee without ever taking its address.
    A copy needs the function object that the local [[getter]] returns. *)
Definition copies_global (md : module) n :=
  exists f b d, In (IFunc f) md /\ In b (fn_blocks f) /\
    In (Let d P Copy [Global n]) (b_insts b).

Definition local_value (md : module) n :=
  copies_global md n /\
  Abi.getter_target (Abi.module_symbols md) n = Plan.GetLocal n /\
  exists g, find_direct n md = Some (Defined g).

(** A file can take the address of an object such as stderr without
    defining it. We exclude names that the file also calls directly.
    The IR treats a direct call to a global data address as a trap. *)
Definition value_only_import (md : module) n :=
  copies_global md n /\ Abi.getter_target (Abi.module_symbols md) n = Plan.GetExternal n /\
  find_direct n md = None /\ find_alias n md = None /\ Validate.data_named md n = false /\
  is_free_name n = false /\ existsb (fun it => Validate.calls_global it n) md = false.

(** The defining file keeps the object's label private. Its [[getter]]
    returns the payload address in both registers. The header tells the
    caller whether the object permits writes. *)
Definition linked_data_getter (rt : Amd64Flow.linkage) n b flag :=
  exists u t obj, call_helper rt (Layout.getter_symbol (Layout.name_text n)) u = Some t /\
    get_reg S64 RAX t = b /\ get_reg S64 RDX t = b /\
    Amd64Checks.header_at (set_reg S64 RCX b t) b obj flag /\
    r_kind obj = GlobalData /\ r_life obj = Live.

(** The environment describes the program as this linkage places it.
    A global pointer addresses the payload after the two header words.
    Its [[capability]] records whether the object is read-only.
    A function pointer carries the name of the definition at that address. *)
Record environment_of (program : module) (runtime : Amd64Flow.linkage) (environment : genv) : Prop := {
  environment_base : program_environment program environment;
  linked_global : forall n lk align items linkage flags header,
    In (IData n lk align items) program -> EmitData.linkage_flags lk = Some (linkage,flags) ->
    symbol_address runtime (Layout.data_object_symbol (Layout.name_text n)) = Some header ->
    lookup n (ge_globals environment) = Some (mkPtr (header + 16)
      (Amd64Checks.object_cap (global_id (header + 16)) (EmitData.has_readonly flags)));
  linked_function_value : forall n h, local_value program n ->
    symbol_address runtime (Layout.function_object_symbol (Layout.name_text n)) = Some h ->
    lookup n (ge_globals environment) = Some (mkPtr (h + 16) (Fn n));
  linked_imported_value : forall n b flag, value_only_import program n ->
    linked_data_getter runtime n b flag ->
    lookup n (ge_globals environment) = Some (mkPtr b (Amd64Checks.object_cap (global_id b) flag))
}.

(** The examples define no global data. The linker therefore has
    no data addresses to compare with those in the IR. *)
Example function_environment f rt ge : (forall n, ~ copies_global [IFunc f] n) ->
  program_environment [IFunc f] ge -> environment_of [IFunc f] rt ge.
Proof.
  intros NoCopy Env. constructor; [exact Env| | |].
  - intros n lk align items link flags header [Bad|[]]. discriminate.
  - intros n h [Copy _]. contradiction (NoCopy n).
  - intros n b flag [Copy _]. contradiction (NoCopy n).
Qed.

(** The assembler and linker choose the addresses of the assembly lines. *)
Definition line_addresses runtime assembly := addresses runtime assembly.

(** The caller of a prepared call lies outside the compiled file.
    Otherwise the outermost return would resume execution at another
    line instead of returning control to the caller. *)
Definition returns_outside {runtime assembly} (addrs : line_addresses runtime assembly)
    (call : function_call) : Prop :=
  let s := call_machine call in
  line_at addrs (read_at S64 (bytes s) (get_reg S64 RSP s)) = None.

(** The processor [amd64_reaches] a line of the assembly in some state
    when it can arrive there from the call by executing instructions.
    The runtime's helpers may leave anything they like in the
    registers that the calling convention lets them destroy. *)
Definition amd64_reaches {runtime assembly} (addrs : line_addresses runtime assembly)
    (call : function_call) (pc : nat) (state : machine) : Prop :=
  exists clobbers tick,
    arrives addrs clobbers (call_label call) (call_machine call) tick pc state.

(** The last instruction runs with the same choices of undefined
    flags as the prefix. The caller observes the state after it. *)
Definition amd64_stops {runtime assembly} (addrs : line_addresses runtime assembly)
    (call : function_call) why state :=
  exists clobbers tick pc u op suffix args,
    arrives addrs clobbers (call_label call) (call_machine call) tick pc u /\
    nth_error assembly pc = Some (Ins op suffix args) /\
    file_step addrs (clobbers tick pc) pc (Ins op suffix args) u = Some (Halt why, state).

(** Whatever values the undefined flags take, the processor must
    either move to another line or stop for a reason the model names. *)
Definition amd64_can_step {runtime assembly} (addrs : line_addresses runtime assembly) pc state :=
  forall op suffix args, nth_error assembly pc = Some (Ins op suffix args) ->
    forall h, exists act v, file_step addrs h pc (Ins op suffix args) state = Some (act,v).

(** The outside relation describes how a function that this file does
    not define can change the IR state. The safety guarantee depends on
    that choice because the caller can use any [[capability]] the relation
    lets it receive. [OpenIR.E_safe] describes a library by its contract,
    while [LinkedIR.E_link] follows actual runs in other files when the
    linker supplies their validated definitions. *)
Section Outside.
Context (E : OpenIR.effect).

(** An IR run may call a function that this file does not define.
    The caller may also reach that function through a pointer that
    passed its function check. We model only normal returns from such
    calls. [OpenIR.E_safe] lets the callee write through the
    [[capability|capabilities]] it receives from
    arguments and globals, including those it can read through pointers.
    It may free only live heap objects it can reach this way, never stack
    objects. It may also allocate heap objects within the size and address
    limits. It can return capabilities only for what it received or created.

    If no run reaches an outside call, [closed_ir_runs] shows that the
    ordinary IR steps reach exactly the same configurations. *)
Definition ir_runs environment := OpenIR.open_reachable E environment.

Lemma closed_ir_runs ge c c' :
  (forall d site, reachable ge c d -> ~ OpenIR.open_site ge d site) ->
  (ir_runs ge c c' <-> reachable ge c c').
Proof. exact (OpenIR.closed_reachable E ge c c'). Qed.

(** A finished call records the memory at the final IR configuration.
    Negative fuel lets the call run without a block limit. *)
Definition ir_finishes environment (call : function_call) o m :=
  exists frame fuel ir,
    call_frame (call_function call) (call_arguments call) = Some frame /\ fuel < 0 /\
    ir_runs environment (mkConfig frame [] (call_memory call) fuel) ir /\
    final environment ir o /\ c_mem ir = m.

(** The instruction at a line is [recognised] when the audit knows
    which memory it touches. *)
Definition recognised (assembly : list line) (pc : nat) : Prop :=
  forall op suffix args, nth_error assembly pc = Some (Ins op suffix args) ->
    exists effect, file_decode assembly (Ins op suffix args) = Some effect.

(** The instruction at a line [amd64_attempts] an access when its memory
    operand names those bytes in the current state. The attempt
    counts even when the instruction would fault. *)
Definition amd64_attempts {runtime assembly} (addrs : line_addresses runtime assembly)
    (pc : nat) (state : machine) (access : memory_access) : Prop :=
  exists op suffix args effect,
    nth_error assembly pc = Some (Ins op suffix args) /\
    file_decode assembly (Ins op suffix args) = Some effect /\
    file_attempted addrs effect state (access_address access) (access_size access) (access_rights access).

(** The IR [ir_reaches] a configuration when its own semantics steps
    there from the same call. *)
Definition ir_reaches (environment : genv) (call : function_call) (ir : config) : Prop :=
  exists frame fuel,
    call_frame (call_function call) (call_arguments call) = Some frame /\
    ir_runs environment (mkConfig frame [] (call_memory call) fuel) ir.

(** A [[capability]] must grant the requested bytes and rights through
    an operand of the next instruction. Two other cases permit only
    reads. At the first entry the adapter reloads fixed arguments from
    the frame's [[snapshot]]. A successful [VaArg] uses the capability
    that it loads from memory alongside the cursor. *)
Definition capability_permits (ir : config) (access : memory_access) : Prop :=
  let fr := c_frame ir in let e := fr_env fr in let pt := fr_at fr in let m := c_mem ir in
  let p := access_address access in let n := access_size access in let need := access_rights access in
  access_through e m (next_uses pt) p n need \/
  snapshot_read (fr_fn fr) pt e m p n need \/ cursor_read pt e m p n need.

(** Changing the next choice of flags cannot change the state the
    processor has already reached. Labels consume no choices. *)
Lemma same_prefix {runtime assembly} (addrs : line_addresses runtime assembly)
    hs entry s tick pc v other :
  arrives addrs hs entry s tick pc v ->
  (forall n p, (n < tick)%nat -> other n p = hs n p) ->
  arrives addrs other entry s tick pc v.
Proof.
  intro Run. induction Run; intro Same.
  - now apply at_entry.
  - eapply at_label; [now apply IHRun|eassumption].
  - eapply at_next; [|exact H|].
    + apply IHRun. intros i p Earlier. apply Same. now apply Nat.lt_lt_succ_r.
    + rewrite Same by apply Nat.lt_succ_diag_r. exact H0.
  - eapply at_resume; [|exact H| |exact H1].
    + apply IHRun. intros i p Earlier. apply Same. now apply Nat.lt_lt_succ_r.
    + rewrite Same by apply Nat.lt_succ_diag_r. exact H0.
Qed.

(** ## What does GIMSO guarantee?

    The theorem asks nothing of the C source or the optimizer.
    When we instrument well-formed IR, the result always passes
    validation. Removing redundant checks from that result keeps it valid.

    For example, a program can try to read past the end of an array.
    The validator need not decide whether the index is in bounds.
    It checks that the IR requires permission for the read. The two
    proofs are [PizlonateProof.pizlonate_module_valid] for inserting
    checks and [ChecksProof.checks_module_preserves_valid] for removing them.

    We can prove safety for one group of programs at a time. We name
    that group [covered]. We assume that runtime helpers keep their
    promises and that the caller follows the Fil-C calling convention.
    We write [honest] and [ready] for these two assumptions.

    A function gives up its stack frame when it returns. We therefore
    check which bytes it owns at each step. The set [owned] can include
    the thread record, object headers and shadow words.

    At the end of a run, we read the registers and memory to recover
    the IR outcome and its final memory. The relation [result] says
    when these two views agree. *)

Section Gimso.

Context (covered : module -> Prop)
        (honest : Amd64Flow.linkage -> Prop)
        (ready : module -> function_call -> Prop)
        (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
        (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop).

(** The linker must resolve each import to a compiled function in
    another file with the same signature and enough stack. We assume
    that the runtime accepts the sites this execution reaches. Deriving
    that premise from a model of the runtime remains open. *)
Context (linked : forall runtime assembly, line_addresses runtime assembly -> module -> genv -> Prop)
        (sites : forall runtime assembly, line_addresses runtime assembly -> module -> function_call -> Prop).

(** A prepared call names a function of the program. Its caller follows
    the calling convention and supplies an external return address. *)
Definition prepared (program : module) {runtime assembly} (addrs : line_addresses runtime assembly)
    (call : function_call) : Prop :=
  In (IFunc (call_function call)) program /\ ready program call /\ returns_outside addrs call.

(** The compiled code [owns] an access when the bytes lie in storage
    that belongs to the code itself at this point of the run or one
    IR step later, after a helper has updated the object's metadata. *)
Definition owns runtime assembly (call : function_call) (ir : config) (state : machine) (access : memory_access) : Prop :=
  owned call (c_mem ir) state
        (access_address access) (access_size access) (access_rights access) \/
  file_read runtime assembly
        (access_address access) (access_size access) (access_rights access) \/
  singleton_read runtime access \/ marking_read runtime access \/ function_object_read runtime access \/
  let fr := c_frame ir in operand_header (fr_fn fr) (fr_at fr) (fr_env fr)
    (access_address access) (access_size access) (access_rights access).

(** A word outside the caller's loan does not become writable when
    the file reserves it for a getter. *)
Example cache_write_not_owned rt assembly call ir state p :
  getter_read rt assembly p 8 Read -> ~ owned call (c_mem ir) state p 8 Write ->
  ~ owns rt assembly call ir state (mkMemoryAccess p 8 Write).
Proof.
  intros _ Outside [Loan|[Cache|[[Bad _]|[[Bad _]|[[Bad _]|[Bad _]]]]]];
    [exact (Outside Loan)|exact (cache_write_denied rt assembly p Cache)|discriminate..].
Qed.

Let layout_of program := allocated_layout (Abi.module_symbols program).

(** The register allocator checks one instruction at a time. To use
    its proof we restrict the programs we accept to those it can check
    and require the compiler to keep the reads they need. *)
Hypothesis covered_allocates : forall program,
  covered program -> plain_module program /\ no_dropped_reads program.

(** The compiler's homes are a sound allocation for every covered
    program. [OpenLocated.open_allocated_sound] proves it from the
    register allocator's own checks and the layout of the frame. *)
Lemma allocation : forall program,
  validated program -> covered program ->
  OpenLocated.open_allocation_sound E program (layout_of program).
Proof.
  intros program Valid Covered.
  destruct (covered_allocates program Covered) as (Plain & Reads).
  exact (OpenLocated.open_allocated_sound E program Valid Plain Reads).
Qed.

(** The emitted lines implement the located program under a runtime
    that keeps its contracts. *)
Hypothesis selection : forall program assembly runtime (addrs : line_addresses runtime assembly)
    clobbers environment,
  validated program -> covered program -> compiles_to_amd64 program assembly ->
  environment_of program runtime environment -> honest runtime -> linked runtime assembly addrs program environment ->
  inhabited (SelectFile.selected (OutsideStep:=E) (fun call => ready program call /\ returns_outside addrs call /\
               sites runtime assembly addrs program call)
               owned result addrs clobbers environment (layout_of program)).

(** AMD64 assembly is [memory_safe] for a program when no run of it
    reaches an access that nothing justifies. Let an honest runtime and a
    prepared call run the assembly to any line. The audit recognises
    each instruction there and the processor can execute it. The IR reaches a
    configuration from the same call that justifies each attempted access.
    The processor may use the frame and thread storage that the caller
    lends it. It may read the header of an object that the machine still
    holds and use that object's shadow array. It may read the file's own
    getter caches, the header of the runtime's free singleton, and the
    four-byte flag in which the runtime records whether the collector is marking.
    It may also read a function object's eight-byte upper bound, its
    flag byte at offset 14 and a variadic function's linked body word.
    A check may read the bound, tag word or flag bytes of the handle
    it checks. [checked_home] relates the checked operand to the lower
    word held by the machine.
    Every payload access needs
    a [[capability]] that the IR holds or loads and that permits the access. *)
Definition memory_safe (program : module) (assembly : list line) : Prop :=
  forall runtime (addrs : line_addresses runtime assembly) environment call pc state,
    honest runtime -> environment_of program runtime environment -> linked runtime assembly addrs program environment ->
    prepared program addrs call -> sites runtime assembly addrs program call ->
    amd64_reaches addrs call pc state ->
    recognised assembly pc /\ amd64_can_step addrs pc state /\
    exists ir, ir_reaches environment call ir /\
      forall access, amd64_attempts addrs pc state access ->
        owns runtime assembly call ir state access \/ capability_permits ir access.

(** Take any validated program in the covered set, however wrong its
    C source was. If the backend compiles it, the assembly is memory
    safe. A backend that declines to compile it produces nothing unsafe. *)
Theorem GIMSO : forall program assembly,
  validated program -> covered program -> compiles_to_amd64 program assembly ->
  memory_safe program assembly.
Proof.
  intros program assembly Valid Covered Built runtime addrs environment call pc state
    Honest Module Link (Member & Entry & Outside) Sites (hs & tick & Run).
  pose proof (conj Entry (conj Outside Sites)) as Ready.
  pose proof (fun choices => selection program assembly runtime addrs choices environment
    Valid Covered Built Module Honest Link) as Select.
  destruct (Select hs) as [sel].
  destruct (arrives_located _ _ _ _ _ _ _ sel _ _ _ _ Ready Run)
    as (fr & st & fuel & l & Frame & Neg & Loaded & Prefix & Rep).
  destruct (line_state _ _ _ _ _ _ _ sel _ _ _ _ Rep) as (last & Tail & Permit).
  split; [|split].
  - intros op suffix args At.
    destruct (Permit _ _ _ At) as (o & Decode & _).
    now exists o.
  - intros op suffix args At h.
    set (choices := fun n p => if Nat.ltb n tick then hs n p else h).
    assert (Earlier : forall n p, (n < tick)%nat -> choices n p = hs n p).
    { intros n p Lt. unfold choices. now rewrite (proj2 (Nat.ltb_lt n tick) Lt). }
    destruct (Select choices) as [next].
    destruct (arrives_located _ _ _ _ _ _ _ next _ _ _ _ Ready
      (same_prefix _ _ _ _ _ _ _ _ Run Earlier)) as (_ & _ & _ & l' & _ & _ & _ & _ & R).
    pose proof (sel_progress _ _ _ _ _ _ _ next _ _ tick _ _ _ _ _ R At) as Step.
    unfold choices in Step. now rewrite Nat.ltb_irrefl in Step.
  - assert (Start : starts (layout_of program) (call_function call) (call_arguments call)
      (call_memory call) fuel (mkConfig fr [] (call_memory call) fuel)
      (mkLConfig (placed fr st) [] (call_memory call) fuel)).
    { exists fr, st. split; [exact Frame|]. split; [exact Loaded|]. split; reflexivity. }
    destruct (allocation program Valid Covered environment _ _ _ _ _ _ (proj1 (environment_base _ _ _ Module)) Member Start last
      (rt_trans _ _ _ _ _ Prefix (OpenLocated.lift_run _ _ _ _ _ Tail)))
      as (ir & Reach & Match & Cut & _).
    exists ir. split; [exists fr, fuel; now split|].
    intros access (op & suffix & args & effect & At & Decode & Touch).
    destruct (Permit _ _ _ At) as (o & Dec & Operands).
    rewrite Decode in Dec. injection Dec as <-.
    destruct (Operands _ _ _ Touch) as [Own|[Cache|(_ & _ & Access)]].
    + left. left. destruct Match as (_ & _ & Mem & _). rewrite Mem. exact Own.
    + left. right. destruct access. destruct Cache as [A|[A|[A|A]]]; auto 6.
    + destruct Access as [Operand|Other].
      { right. left. exact (access_matches _ _ _ _ _ _ Match Operand). }
      destruct Match as ((Fn & _ & _ & Point) & _ & Mem & _ & Reads).
      destruct Other as [Snapshot|[Cursor|Header]].
      * right. right. cbn zeta. rewrite Fn,Point,Mem. left.
        destruct Snapshot as (R & Width & Var & label & b & i & AtEntry & Binding & Rest).
        split; [exact R|]. split; [exact Width|]. split; [exact Var|]. exists label,b,i.
        split; [exact AtEntry|]. split; [now rewrite <- (Cut label AtEntry Var)|exact Rest].
      * right. right. cbn zeta. rewrite Fn,Point,Mem. right.
        destruct Cursor as (R & label & d & k & q & rest & j & ptr & x & next & Here & Binding & Rest).
        split; [exact R|]. exists label,d,k,q,rest,j,ptr,x,next. split; [exact Here|]. split; [|exact Rest].
        rewrite <- (Reads _ q (loses_same _ _)); [exact Binding|rewrite Here; now left].
      * left. right. right. right. right. right. cbn zeta. rewrite Fn,Point.
        destruct Header as (R & q & a & cap & b & Test & Binding & Rest).
        split; [exact R|]. exists q,a,cap,b. split; [exact Test|]. split; [|exact Rest].
        rewrite <- (Reads _ q (loses_same _ _)); [exact Binding|now apply (SelectTerms.checked_use _ _ _ Test)].
Qed.

(** The IR has no stack limit and its integer division is total.
    Neither a stack overflow nor a divide fault needs an IR outcome. *)
Definition processor_exception why := why = Procedure StackOverflow \/ why = DivisionFault.

(** A return must deliver the result of the IR call. A reporter never
    returns, so the IR call must finish with the outcome it reports.
    The explicit invalid opcode must correspond to an unreachable jump.
    When the list word [fails both checks](https://filnix.org/stream/b-2026-12-29-va-arg-diagnostic.html),
    the va_arg helper may report misalignment where the IR reports a bounds failure. *)
Definition ir_outcome environment call why state :=
  match why with
  | Procedure reason => exists o m, ir_finishes environment call o m /\
      same_exit reason o /\ result call reason state o m
  | InvalidOpcode => exists m, ir_finishes environment call Unreachable m
  | DivisionFault => False
  | Escaped _ => False
  | Reporter o => exists m, ir_finishes environment call o m
  | RuntimeStop name stop => exists m reason, ir_finishes environment call (Semantics.Trap reason) m /\
      helper_trap name m state stop reason
  end.

(** The IR has no processor faults or limits on runtime storage.
    It also lacks exits from callbacks and assertions about the runtime's
    private state. Apart from division faults, stack overflow, runtime
    memory exhaustion, requests above the heap's maximum alignment,
    callback exits, failed runtime assertions and library aborts, every
    machine stop must match an outcome of the IR call.

    A call into another file or a library, a redirected call and a
    callback may each report a failed assertion, and we excuse the stop.
    They could already report exhausted memory in the same places, with
    the same excuse. No contract in this directory names the new reason
    for a particular call yet. The contract for setjmp, which we are still
    proving, will name it for two. The function [zlongjmp] stops when the
    thread defers signals less deeply than it did at the matching setjmp.
    The function [filc_jmp_buf_recreate] stops on a second visit to a
    setjmp when the thread's native frame or its number of allocation
    roots has changed.

    A library can reject a call without producing an IR outcome. Under
    the five contracts of the linked image, only a call that a library
    serves can report [LibraryAbort]. [DeliveryDesign.answer] covers
    thunks and redirects, and [SelectLibrary.library_answer] covers
    generic calls. A single file cannot tell who will answer a call
    that leaves the file. It allows a library abort wherever it allows
    [FailedAssertion] and [CallbackExit] at such a call.

    The compiler's own helpers cannot report either a library abort or
    a failed assertion, as [helpers_never_abort] and [helpers_never_assert]
    show. The contracts for free, getters, initializers, atomic operations
    and promotion also exclude library aborts. A failed pointer check at
    a compiler helper still needs a matching trap. *)
Definition preserves_outcomes program assembly :=
  forall runtime (addrs : line_addresses runtime assembly) environment call why state,
    honest runtime -> environment_of program runtime environment -> linked runtime assembly addrs program environment ->
    prepared program addrs call -> sites runtime assembly addrs program call ->
    amd64_stops addrs call why state ->
    ir_outcome environment call why state \/ processor_exception why \/ runtime_exception why state.

Theorem partial_correctness : forall program assembly,
  validated program -> covered program -> compiles_to_amd64 program assembly ->
  preserves_outcomes program assembly.
Proof.
  intros program assembly Valid Covered Built runtime addrs environment call why state Honest Module Link
    (Member & Entry & Outside) Sites (hs & tick & pc & u & op & suffix & args & Run & At & StopAt).
  pose proof (conj Entry (conj Outside Sites)) as Ready.
  destruct (selection program assembly runtime addrs hs environment Valid Covered Built Module Honest Link) as [sel].
  destruct (arrives_located _ _ _ _ _ _ _ sel _ _ _ _ Ready Run)
    as (fr & st & fuel & l & Frame & Neg & Loaded & Prefix & Rep).
  pose proof (sel_stop _ _ _ _ _ _ _ sel _ _ tick _ _ _ _ _ _ _ Rep At StopAt) as Ended.
  assert (Finish : forall last o, lreachable environment (layout_of program) l last ->
    lfinal environment (layout_of program) last o -> ir_finishes environment call o (lc_mem last)).
  { intros last o Tail Done.
    assert (Start : starts (layout_of program) (call_function call) (call_arguments call)
      (call_memory call) fuel (mkConfig fr [] (call_memory call) fuel)
      (mkLConfig (placed fr st) [] (call_memory call) fuel)).
    { exists fr, st. split; [exact Frame|]. split; [exact Loaded|]. split; reflexivity. }
    destruct (allocation program Valid Covered environment _ _ _ _ _ _ (proj1 (environment_base _ _ _ Module)) Member Start last
      (rt_trans _ _ _ _ _ Prefix (OpenLocated.lift_run _ _ _ _ _ Tail))) as (ir & Reach & (_ & _ & Mem & _) & _ & Final).
    exists fr, fuel, ir. repeat split; try assumption. exact (Final _ Done). }
  destruct why as [reason| | |reason|name stop|address].
  - destruct reason; [| |right; left; left; reflexivity].
    all: destruct Ended as (last & o & Tail & Done & Exit & Result).
    all: left; exists o, (lc_mem last); split; [exact (Finish _ _ Tail Done)|now split].
  - destruct Ended as (last & Tail & Done). left. exists (lc_mem last). exact (Finish _ _ Tail Done).
  - right. left. right. reflexivity.
  - destruct Ended as (last & Tail & Done). left. exists (lc_mem last). exact (Finish _ _ Tail Done).
  - destruct Ended as [Exempt|(last & reason & Tail & Done & Match)].
    + right. right. exact Exempt.
    + left. exists (lc_mem last), reason. split; [exact (Finish _ _ Tail Done)|exact Match].
  - destruct Ended.
Qed.

End Gimso.

(** ## Safety from one entry *)

(** A client can call one function in a file without reaching all
    its neighbours. We let the coverage check depend on that entry,
    but keep the whole file for allocation, linking and execution. *)
Section Entry.
Context (covered_at : module -> func -> Prop)
        (honest : Amd64Flow.linkage -> Prop)
        (ready : module -> function_call -> Prop)
        (owned : function_call -> mem -> machine -> Z -> Z -> rights -> Prop)
        (result : function_call -> procedure_exit -> machine -> outcome -> mem -> Prop)
        (linked : forall runtime assembly, line_addresses runtime assembly -> module -> genv -> Prop)
        (sites : forall runtime assembly, line_addresses runtime assembly -> module -> function_call -> Prop).

Definition from_entry f program call := ready program call /\ call_function call = f.

Hypothesis entry_allocates : forall program f,
  covered_at program f -> plain_module program /\ no_dropped_reads program.

Hypothesis selection_entry : forall program assembly runtime (addrs : line_addresses runtime assembly)
    clobbers environment f,
  validated program -> In (IFunc f) program -> covered_at program f -> compiles_to_amd64 program assembly ->
  environment_of program runtime environment -> honest runtime -> linked runtime assembly addrs program environment ->
  inhabited (SelectFile.selected (OutsideStep:=E) (fun call => from_entry f program call /\ returns_outside addrs call /\
               sites runtime assembly addrs program call)
               owned result addrs clobbers environment (allocated_layout (Abi.module_symbols program))).

(** The instruction proof covers the entry and everything it can
    call inside the file. It need not cover other functions in the
    file, but the compiler must still compile the whole file. *)
Theorem GIMSO_entry program assembly f : validated program -> In (IFunc f) program ->
  covered_at program f -> compiles_to_amd64 program assembly ->
  memory_safe honest (from_entry f) owned linked sites program assembly.
Proof.
  intros Valid Member Covered.
  exact (GIMSO (fun md => In (IFunc f) md /\ covered_at md f) honest (from_entry f) owned result linked sites
    (fun md H => entry_allocates md f (proj2 H))
    (fun md code rt a hs ge V H => selection_entry md code rt a hs ge f V (proj1 H) (proj2 H))
    program assembly Valid (conj Member Covered)).
Qed.

Theorem partial_correctness_entry program assembly f : validated program -> In (IFunc f) program ->
  covered_at program f -> compiles_to_amd64 program assembly ->
  preserves_outcomes honest (from_entry f) result linked sites program assembly.
Proof.
  intros Valid Member Covered.
  exact (partial_correctness (fun md => In (IFunc f) md /\ covered_at md f) honest (from_entry f) owned result linked sites
    (fun md H => entry_allocates md f (proj2 H))
    (fun md code rt a hs ge V H => selection_entry md code rt a hs ge f V (proj1 H) (proj2 H))
    program assembly Valid (conj Member Covered)).
Qed.
End Entry.
End Outside.

(** A library without a compiled body uses the capability contract. *)
Definition GIMSO_library := GIMSO OpenIR.E_safe.

(** The same contract determines which library outcomes the caller can observe. *)
Definition partial_correctness_library := partial_correctness OpenIR.E_safe.

(** Validation alone cannot guarantee that the backend accepts each
    instruction or gives distinct labels to distinct blocks. These
    two checks decide whether the backend produces a file with unique
    symbolic labels, independently of the selection proof. *)
Theorem backend_completeness : forall program,
  validated program ->
  ((exists assembly, compiles_to_amd64 program assembly) <->
   SelectTotal.backend_ready program = true /\ SelectNames.names_apart program = true).
Proof.
  intros program Valid. rewrite (SelectNames.ready_file program Valid). split.
  - intros (assembly & outputs & Built & Lines & Unique). subst assembly.
    exists outputs. now split.
  - intros (outputs & Built & Unique). exists (Amd64AuditCompiler.output_lines outputs), outputs.
    repeat split; assumption.
Qed.
