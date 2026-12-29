(** Copying a 32-bit integer to the same register looks redundant,
    but the copy also clears the high bits. What happens if the compiler
    removes it? We show that the value the program reads already fits
    in 32 bits, even when a caller passed a wider argument. *)

From Stdlib Require Import String List Bool ZArith Relations Lia.
From Nanofil Require Import Term Syntax Maps Values Memory Semantics.
From Nanofil Require Validate IRNotation.
From Backend Require Import Abi Regs Located LocatedAllocation LocatedLive LocatedNeed LocatedCuts LocatedCoverage.
From Backend Require LocatedMemory LocatedResult LocatedBindings.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope Z_scope.

(** A [[class]] determines the width of a bit pattern. A pointer or
    check carries a pointer word, and a [[limit]] can occupy class L
    without representing an integer. *)
Definition canonical (k : class) (x : word) : Prop :=
  match k, x with
  | (W | Single), WInt n => 0 <= n < 2 ^ 32
  | (L | Double), WInt n => 0 <= n < 2 ^ 64
  | Extended, WInt n => 0 <= n < 2 ^ 80
  | L, WLimit _ _ | (P | A | F), WPtr _ => True
  | _, _ => False
  end.

Lemma canonical_at_class k x : canonical k x -> word_at_class k x = Some x.
Proof.
  destruct k, x; try contradiction; try reflexivity; intro Range;
    unfold word_at_class; rewrite Z.mod_small by exact Range; reflexivity.
Qed.

(** Extra variadic arguments have no declared parameter class. Only the
    fixed prefix enters the environment. A direct call checks that prefix
    against the resolved signature, including calls through aliases.
    [arg_x] reads each argument with [value_x], so even a wide literal
    at class W already fits. At generic entry [generic_word] narrows
    arguments that change class to W. The [[snapshot]] keeps the original
    packet, including its fixed prefix.

    How do later instructions keep a 32-bit value within range?
    A [[phi]] reads it at the declared width, and a return converts it
    to the width the caller expects. Arithmetic discards any excess
    bits. A load or a compare-and-swap can extend a smaller integer
    first, but keeps only the bits that fit the result. A 32-bit
    variadic argument fits because the interpreter assembles it from
    four bytes, each between 0 and 255.

    An external caller cannot supply a [[limit]]. Inside checked IR,
    [stage_func] uses [limit_reads] to restrict a limit name to the
    second operand of [CheckLimit]. *)
Definition canonical_args (f : func) (xs : list word) :=
  Forall2 (fun k x => canonical k x /\ match x with WLimit _ _ => False | _ => True end)
    (map fst (fn_params f)) (firstn (List.length (fn_params f)) xs).

(** Global addresses fit in machine words, and the external free
    operation preserves byte values. *)
Definition canonical_environment := LocatedMemory.canonical_environment.

(** Each byte that the program can load fits in eight bits. *)
Definition canonical_memory := LocatedMemory.canonical_memory.

(** An indirect call can convert a pointer to an integer by copying
    its address. The address must already fit the integer register. *)
Definition pointer_arguments (xs : list word) := Forall LocatedMemory.bounded_word xs.

(** The simulation needs the IR fact only at the current instruction.
    A suspended caller needs it when execution resumes, after the
    return has supplied the new bindings. *)
Definition typed_operands (md : module) (fr : frame) :=
  In (IFunc (fr_fn fr)) md /\
  forall n k, In n (next_uses (fr_at fr)) -> In (n,k) (function_temps (fr_fn fr)) ->
    exists x, lookup n (fr_env fr) = Some x /\ canonical k x.

(** A [[check]] may need one pointer now and leave others for later
    instructions. The IR keeps a binding for each of these pointers,
    even when the processor has not yet read its register. *)
Theorem bindings_run md ge f xs m fuel c0 :
  Validate.valid md = Some true -> ge_module ge = md -> In (IFunc f) md ->
  canonical_environment ge -> canonical_memory m -> pointer_arguments xs -> canonical_args f xs ->
  (exists fr, call_frame f xs = Some fr /\ c0 = mkConfig fr [] m fuel) ->
  forall c, reachable ge c0 c -> LocatedBindings.state_form md c.
Proof.
  intros V G M Env Mem Ptr Args (fr & Frame & ->) c Run.
  assert (A : Forall2 LocatedResult.form (map fst (fn_params f)) (firstn (List.length (fn_params f)) xs)).
  { assert (P : Forall LocatedMemory.bounded_word (firstn (List.length (fn_params f)) xs)).
    { apply Forall_forall. intros x X. eapply Forall_forall; [exact Ptr|].
      rewrite <- (firstn_skipn (List.length (fn_params f)) xs). apply in_or_app. now left. }
    clear - P Args. unfold canonical_args in Args. induction Args; [constructor|]. inversion P; subst.
    constructor; [destruct H as [C _]; destruct x,y; first [exact C|assumption]|auto]. }
  assert (Initial : LocatedBindings.state_form md (mkConfig fr [] m fuel))
    by (split; [exact I|exact (LocatedBindings.entry_form md f (xs,xs) fr V M A Frame)]).
  assert (End : canonical_memory (c_mem c) /\ LocatedBindings.state_form md c).
  { change (canonical_memory (c_mem (mkConfig fr [] m fuel))) in Mem.
    clear Frame. induction Run.
    - split; [eapply LocatedMemory.memory_step|eapply LocatedBindings.state_step]; eassumption.
    - auto.
    - destruct (IHRun1 Mem Initial) as [Bytes State]. now apply IHRun2. }
  exact (proj2 End).
Qed.

Lemma state_operands md c : Validate.valid md = Some true ->
  LocatedBindings.state_form md c -> typed_operands md (c_frame c).
Proof.
  intros V (_ & Member & Bound & D & Ready & Present). split; [exact Member|].
  intros n k Use K. specialize (Present n (operands _ _ _ _ V Member Ready n Use)).
  destruct (lookup _ _) as [x|] eqn:X; [|contradiction]. exists x. split; [reflexivity|].
  specialize (Bound _ _ _ K X). destruct k,x; first [exact Bound|exact I].
Qed.

(** Once a program stops using a value, the compiler can reuse its
    register. The IR still remembers the old value until the function
    returns. We therefore compare only the values that the next
    instruction reads. *)
Theorem typed_run md ge f xs m fuel c0 :
  Validate.valid md = Some true -> ge_module ge = md -> In (IFunc f) md ->
  canonical_environment ge -> canonical_memory m -> pointer_arguments xs -> canonical_args f xs ->
  (exists fr, call_frame f xs = Some fr /\ c0 = mkConfig fr [] m fuel) ->
  forall c, reachable ge c0 c -> typed_operands md (c_frame c).
Proof.
  intros V G M Env Mem Ptr Args Start c Run. apply state_operands; [exact V|].
  exact (bindings_run md ge f xs m fuel c0 V G M Env Mem Ptr Args Start c Run).
Qed.

Definition located_operands (lo : layout) (l : lconfig) :=
  let lf := lc_frame l in let pm := lo_place lo (lf_fn lf) in
  forall n k, In n (next_uses (lf_at lf)) -> In (n,k) (pm_temps pm) ->
    exists x, lookup n (view pm (lf_store lf)) = Some x /\
      read_temp pm (lf_store lf) n k = Some x /\ word_at_class k x = Some x.

Theorem operand_canonical md ge f xs m fuel c0 start :
  let lo := allocated_layout (module_symbols md) in
  Validate.valid md = Some true -> plain_module md -> no_dropped_reads md ->
  ge_module ge = md -> In (IFunc f) md -> starts lo f xs m fuel c0 start ->
  (forall c, reachable ge c0 c -> typed_operands md (c_frame c)) ->
  forall l, lreachable ge lo start l -> located_operands lo l.
Proof.
  intros lo V Plain Reads G M Start Typed l Reach.
  destruct (allocated_sound md V Plain Reads ge f xs m fuel c0 start G M Start l Reach)
    as (c & Steps & (Same & _ & _ & _ & Equal) & _).
  destruct Same as (Fn & _ & _ & At). destruct (Typed c Steps) as [Member Bound].
  rewrite Fn in Member, Bound. rewrite At in Bound.
  intros n k Use K. pose proof K as Class. unfold lo in Class. rewrite allocated_inventory in Class.
  destruct (Bound n k Use Class) as (x & Lookup & Form).
  specialize (Equal _ n (loses_same _ _) Use). rewrite Lookup in Equal.
  exists x. split; [exact Equal|]. split; [|now apply canonical_at_class].
  rewrite <- Equal. symmetry. apply view_read.
  - exact (in_map fst _ _ K).
  - intros j J. assert (j = k) by (eapply unique_class; [|exact J|exact K];
      unfold lo; rewrite allocated_inventory; exact (valid_function_temps _ _ V Member)).
    now subst j.
Qed.

(** To know that an instruction will read a value of the right type,
    we need only check the program and the state in which it starts. *)
Corollary located_typed md ge f xs m fuel c0 start :
  let lo := allocated_layout (module_symbols md) in
  Validate.valid md = Some true -> plain_module md -> no_dropped_reads md ->
  ge_module ge = md -> In (IFunc f) md -> starts lo f xs m fuel c0 start ->
  canonical_environment ge -> canonical_memory m -> pointer_arguments xs -> canonical_args f xs ->
  forall l, lreachable ge lo start l -> located_operands lo l.
Proof.
  intros lo V Plain Reads G M Start Env Mem Ptr Args.
  apply (operand_canonical _ _ _ _ _ _ _ _ V Plain Reads G M Start).
  apply (typed_run md ge f xs m fuel c0 V G M Env Mem Ptr Args).
  destruct Start as (fr & st & Frame & _ & Initial & _). now exists fr.
Qed.

(** ## An indirect call narrows the fixed argument

    The caller sends all 64 bits in the argument packet. The generic
    entry binds the low 32 bits to the callee's parameter.
    Its first copy therefore reads one even when both names have
    the same register. *)
Module WideArgument.
Import IRNotation.
Definition cp := ir_fn{ "export" "cp"(W %"x") -> (RClass W) {
  @"entry": %"d" : W = Copy %"x" => ret %"d"
} }.
Definition send := ir_fn{ "export" "send"(P %"p") -> (RClass W) {
  @"entry": %"q" : F = CheckFunction %"p";
    rawcall %"r" : W = %"q" (L #4294967297) => ret %"r"
} }.
Definition program := [IFunc send; IFunc cp].
Definition lo := allocated_layout (module_symbols program).
Definition target_ptr := mkPtr 16 (Fn (TAtom "cp")).
Definition ge := mkGenv program [(TAtom "cp",target_ptr)] (fun _ _ => None).
Definition memory := mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None).
Definition args := [WPtr target_ptr].
Definition entry := mkFrame send [(TAtom "p",WPtr target_ptr)] [] None (Enter (TAtom "entry") None).
Definition initial := mkConfig entry [] memory 2.
Definition next c := match step ge c with Next d => d | _ => c end.
Definition copy_state := next (next (next (next initial))).
End WideArgument.
Import WideArgument.

Example accepted : Validate.valid program = Some true /\ plain_module program /\
  no_dropped_reads program /\ canonical_args send args /\ call_frame send args = Some entry.
Proof.
  split; [vm_compute; reflexivity|]. split.
  - intros f [E|[E|[]]]; injection E as <-; reflexivity.
  - split.
    + intros f pl rc bs b i [E|[E|[]]] _ _ _; injection E as <-;
        intros [<-|[]] H; cbn in H; repeat destruct H as [<-|H]; try contradiction; exact I.
    + split; [constructor; [now split|constructor]|reflexivity].
Qed.

Example ir_low_bits : reachable ge initial copy_state /\
  lookup (TAtom "x") (fr_env (c_frame copy_state)) = Some (WInt 1).
Proof.
  split.
  - eapply rt_trans with (y:=next initial); [apply rt_step, step_next; reflexivity|].
    eapply rt_trans with (y:=next (next initial)); [apply rt_step, step_next; reflexivity|].
    eapply rt_trans with (y:=next (next (next initial))); [apply rt_step, step_next; reflexivity|].
    apply rt_step, step_next. reflexivity.
  - reflexivity.
Qed.

(** The caller passes a number that needs more than 32 bits. We start
    just after it checks the function pointer, whose address is in RBX.
    When the called function starts, R10 holds only the low half of
    the argument. *)
Local Definition caller_store : Located.store := fun h => match h with
  | HReg HRbx => CWord (WInt 16)
  | HSlot _ => CCap (Fn (TAtom "cp"))
  | HGhost _ _ => CWord (WPtr target_ptr)
  | _ => CWord (WInt 0)
  end.
Local Definition callee_store : Located.store := fun _ => CNarrow 1.
Local Definition start := mkLConfig (placed entry caller_store) [] memory 2.
Local Definition local_next l :=
  let c := next (config_of lo l) in
  mkLConfig (placed (c_frame c) (lf_store (lc_frame l))) (lc_callers l) (c_mem c) (c_fuel c).
Local Definition dispatch := local_next (local_next start).
Local Definition saved := mkLFrame send caller_store [] None (Exec (TAtom "entry") [] (JRet (Tmp (TAtom "r")))).
Local Definition result := mkPending (CResult (TAtom "r") W) None.
Local Definition called := mkConfig (mkFrame cp [(TAtom "x",WInt 1)] [] None (Enter (TAtom "entry") None))
  [(frame_of lo saved,result)] memory 1.
Local Definition callee := mkLConfig (placed (c_frame called) callee_store) [(saved,result)] memory 1.
Import IRNotation.
Local Definition at_copy := mkLConfig (mkLFrame cp callee_store [] None
  (Exec (TAtom "entry") [ir{ %"d" : W = Copy %"x" }] (JRet (Tmp (TAtom "d"))))) [(saved,result)] memory 0.

Example located_low_bits : starts lo send args memory 2 initial start /\
  lreachable ge lo start at_copy /\ located_operands lo at_copy.
Proof.
  split.
  - exists entry, caller_store. split; [reflexivity|]. split; [|auto].
    intros n k x K X. vm_compute in K. destruct K as [K|[K|[K|[]]]]; injection K as <- <-;
      vm_compute in X; try discriminate; now injection X as <-.
  - split.
    + eapply rt_trans with (y:=local_next start); [apply rt_step|].
      * eapply lstep_local with (c':=next (config_of lo start)) (s0:=caller_store)
          (s1:=caller_store) (s2:=caller_store); try apply loses_same; try reflexivity.
        -- apply step_next. reflexivity.
        -- apply writes_same.
      * eapply rt_trans with (y:=dispatch); [apply rt_step|].
        -- eapply lstep_local with (c':=next (config_of lo (local_next start))) (s0:=caller_store)
             (s1:=caller_store) (s2:=caller_store); try apply loses_same; try reflexivity.
           ++ apply step_next. reflexivity.
           ++ split; [|reflexivity]. intros n k K _. vm_compute in K.
              destruct K as [K|[K|[K|[]]]]; injection K as <- <-; reflexivity.
        -- eapply rt_trans with (y:=callee); apply rt_step.
           ++ eapply lstep_call with (c':=called) (s0:=caller_store) (suspended:=frame_of lo saved).
              ** apply loses_same.
              ** apply step_next. vm_compute. reflexivity.
              ** vm_compute. reflexivity.
              ** intros n k x K X. vm_compute in K. destruct K as [K|[K|[]]]; injection K as <- <-;
                   vm_compute in X; try discriminate; now injection X as <-.
           ++ eapply lstep_local with (c':=config_of lo at_copy) (s0:=callee_store)
                (s1:=callee_store) (s2:=callee_store); try apply loses_same; try reflexivity.
              ** apply step_next. vm_compute. reflexivity.
              ** apply writes_same.
    + intros n k [<-|[]] K. unfold lo in K. rewrite allocated_inventory in K.
      destruct K as [K|[K|[]]]; [injection K as <-|discriminate].
      exists (WInt 1). repeat split; reflexivity.
Qed.

(** ## The upper bound on an empty allocation

    The end of an empty allocation equals its base. Bounding the end
    alone would let the allocator choose the first address past the
    64-bit address space. *)
Module EmptyObject.
Import IRNotation.
Definition f := ir_fn{ "export" "f"() -> (RClass P) {
  @"entry": %"p" : P = (Alloc 8) #0 => ret %"p"
} }.
Definition ge := mkGenv [IFunc f] [] (fun _ _ => None).
Definition initial := mkConfig (mkFrame f [] [] None (Enter (TAtom "entry") None))
  [] (mkMem (fun _ => 0) [] (fun _ => CNone) (fun _ => None)) 1.
Definition at_alloc := match step ge initial with Next c => c | _ => initial end.
End EmptyObject.

Example empty_address : Validate.valid [IFunc EmptyObject.f] = Some true /\
  step EmptyObject.ge EmptyObject.initial = Next EmptyObject.at_alloc /\
  forall c, step_rel EmptyObject.ge EmptyObject.at_alloc c ->
    lookup (TAtom "p") (fr_env (c_frame c)) <> Some (WPtr (mkPtr (2^64) (Obj (new_id (c_mem EmptyObject.at_alloc) (2^64))))).
Proof.
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. intros c S.
  inversion S as [a b NextStep|a q k base AllocStep FreshBase]; subst; [discriminate|].
  vm_compute in AllocStep. injection AllocStep as <- <-.
  destruct FreshBase as [[_ Bound] _]. intro Bad. injection Bad as E. lia.
Qed.
