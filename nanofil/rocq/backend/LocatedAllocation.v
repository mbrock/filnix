(** The register allocator and the frame layout decide where each
    [[temporary]] lives. This file reads those decisions off the
    compiler and states what they must guarantee. Every run of the
    located program has to be a run of the IR.

    The statement is a simulation. It does not mention a particular
    instruction, because a located step runs the IR's own [step]. A
    proof has to show that the homes of the operands an instruction
    reads still hold the values the IR bound to those names. The
    allocation validator checks exactly that on the numbered control
    flow graph.

    A function that calls [setjmp] is an exception. The compiler emits
    it with the stack backend, which does not use the register allocator.
    We still compute a placement for it here, so our theorems describe
    homes that its emitted code does not use. The IR step also gives
    [setjmp] only its first return, and no jump arrives. We need these
    functions in the statement because the allocation theorem covers a
    whole file. No proof about emitted code uses their placement:
    [SelectDriver.items_of] refuses every function that calls [setjmp]. *)

From Stdlib Require Import List String Bool ZArith Relations.
From Backend Require Import Plan Layout Abi Regs Amd64Survives Amd64StaticUsesLines.
From Nanofil Require Import Term Maps Syntax Values Memory Semantics.
From Nanofil Require Validate.
From Backend Require Fuse Amd64AllocatedClasses.
From Backend Require Import Located.
Import ListNotations.
Local Open Scope list_scope.

(** ## The compiler's placement

    The allocator maps a temporary to a register, and the frame
    layout gives every other temporary a slot. Fusion removes some
    definitions from the emitted code. The address of a fused
    [[flight]] stays in a scratch register, and a comparison fused
    with its branch leaves no result. Those temporaries get ghost
    homes, and so does every [[proof]]. *)

(** The temporaries of a function with their classes: its parameters,
    the phi nodes of its blocks and the results of its instructions. *)
Definition function_temps (f : func) : list (name * class) :=
  map (fun p => (snd p, fst p)) (body_params f) ++
  flat_map (fun b => map (fun ph => match ph with Phi d k _ => (d, k) end) (b_phis b) ++
                     flat_map Validate.inst_temp_defs (b_insts b))
           (fn_blocks f).

(** The variadic calling convention adds a hidden parameter. The validator
    reserves its name, so this addition preserves [[ssa]] uniqueness. *)
Corollary valid_function_temps md f : Validate.valid md = Some true -> In (IFunc f) md ->
  NoDup (map fst (function_temps f)).
Proof.
  intros V I. pose proof (Validate.valid_temp_names md f V I) as N.
  assert (Fresh : ~ In va_snapshot (map fst (Validate.temp_defs f))).
  { intros H. apply in_map_iff in H as ([x k] & E & H). cbn in E. subst x.
    discriminate (Amd64AllocatedClasses.validated_name _ _ _ _ V I H). }
  unfold function_temps, body_params. destruct (variadic_func f); [|exact N].
  unfold Validate.temp_defs in N, Fresh. rewrite map_app in N, Fresh.
  rewrite !map_app, <- app_assoc. apply (NoDup_Add (Add_app va_snapshot _ _)). auto.
Qed.

(** The names that the emitted code defines after fusion. *)
Definition materialized (f : func) (ebs : list eblock) : list name :=
  map snd (body_params f) ++
  flat_map (fun eb => map (fun ph => match ph with Phi d _ _ => d end) (eb_phis eb) ++
                      flat_map einst_defs (eb_insts eb))
           ebs.

(** A temporary has a machine home when the emitted code defines it
    and its class is not a proof. *)
Definition has_home (temps : list (name * class)) (kept : list name) (n : name) : bool :=
  existsb (name_eqb n) kept &&
  match lookup n temps with
  | Some (A | F) => false
  | _ => true
  end.

Definition temp_home (rc : rctx) (temps : list (name * class)) (kept : list name)
    (n : name) : home :=
  if has_home temps kept n then
    match key_pm_loc rc (KTmp n) with
    | Some (PmReg r) => HReg r
    | Some (PmSlot off) => HSlot off
    | _ => HGhost n false
    end
  else HGhost n false.

(** The capability of a pointer always lives in a root slot of the
    frame, where the collector can find it. *)
Definition lower_home (rc : rctx) (temps : list (name * class)) (kept : list name)
    (n : name) : home :=
  if has_home temps kept n then
    match slot (rc_cx rc) (KLower (KTmp n)) with
    | Some off => HSlot off
    | None => HGhost n true
    end
  else HGhost n true.

Definition allocated_placement (f : func) (pl : plan) (rc : rctx) : placement :=
  let temps := function_temps f in
  let kept := materialized f (allocated_blocks pl) in
  mkPlacement temps (temp_home rc temps kept) (lower_home rc temps kept).

(** A function that the backend declines has every temporary in a
    ghost home. Its located runs are its IR runs. *)
Definition ghost_placement (f : func) : placement :=
  mkPlacement (function_temps f) (fun n => HGhost n false) (fun n => HGhost n true).

Definition function_placement (sy : symbols) (f : func) : placement :=
  match lower_function sy f with
  | Some pl =>
      match allocated_context sy f pl with
      | Some rc => allocated_placement f pl rc
      | None => ghost_placement f
      end
  | None => ghost_placement f
  end.

(** ## What a step loses

    The allocator assumes that a runtime call destroys the two
    caller-saved registers it hands out. An instruction that calls
    during its reads can lose them before any operand is read. One
    that calls after its reads loses them before it writes a result.
    A direct call finishes reading the arguments before [AInvoke]
    transfers control. Only names needed after the call must survive. *)

Definition scratch_home (h : home) : Prop :=
  exists r, h = HReg r /\ In r caller_saved_hregs.

Definition inst_call (i : inst) : rcall :=
  match i with
  | Let _ _ (Alloc _) _ => RCallAfterReads
  | Let _ W (Setjmp _) [_; _] => RCallDuringReads
  | Let _ P Copy [Global _] => RCallAfterReads
  | Let _ _ VaArg [_] => RCallAfterReads
  | Let _ _ (RawLoadPointer _ es) _ =>
      if existsb is_atomic_read es then RCallAfterReads else RCallNone
  | Let _ _ (RawCas CasP _) _ => RCallDuringReads
  | RawStorePointer _ _ _ _ => RCallDuringReads
  | Call _ _ _ => RCallAfterReads
  | RawCall _ _ _ => RCallDuringReads
  | _ => RCallNone
  end.

Definition allocated_layout (sy : symbols) : layout :=
  mkLayout (function_placement sy)
           (fun _ i h => inst_call i = RCallDuringReads /\ scratch_home h)
           (fun _ i h => inst_call i <> RCallNone /\ scratch_home h)
           (fun _ => scratch_home)
           (fun _ => scratch_home).

(** ## Instructions the allocation proof covers

    The allocator checks a direct call as one plan instruction. Its
    ABI actions read argument words and write result channels, but
    they introduce no new IR [[temporary]].

    [plain_inst] also accepts [Setjmp], as a call that returns once and
    writes one result. We know nothing here about a second return, and
    the compiler does not emit the placement we assign to the function.
    Accepting the instruction lets a file keep its safety proof when one
    of its other functions calls [setjmp]. *)

(** A global symbol can name a direct callee or the target of a
    [[getter]]. It cannot supply a pointer word on its own. *)
Definition plain_value (v : value) : bool :=
  match v with
  | Global _ => false
  | _ => true
  end.

Definition plain_inst (i : inst) : bool :=
  match i with
  | Let _ k o args =>
      (forallb plain_value args || match o, k, args with Copy, P, [Global _] => true | _, _, _ => false end) && true
  | Flight _ _ args lower =>
      forallb plain_value (map Validate.flight_arg_value args) &&
      match lower with LowerNone => true | LowerOf v => plain_value v end
  | RawStore _ _ v a => plain_value v && plain_value a
  | RawStorePointer _ v a _ => plain_value v && plain_value a
  | Call _ (Global _) args => forallb (fun a => plain_value (Validate.arg_value a)) args
  | RawCall _ callee args => plain_value callee && forallb (fun a => plain_value (Validate.arg_value a)) args
  | AsmFixed _ ins _ => forallb plain_value (map snd ins)
  | LocalAlloc _ _ | Touch _ | Loc _ _ | Fence => true
  | _ => false
  end.

Definition plain_jump (j : jump) : bool :=
  match j with
  | JBranch v _ _ | JRet v => plain_value v
  | JRets vs => forallb plain_value vs
  | _ => true
  end.

Definition plain_block (b : block) : bool :=
  forallb (fun ph => match ph with Phi _ _ pairs => forallb (fun p => plain_value (snd p)) pairs end)
          (b_phis b) &&
  forallb plain_inst (b_insts b) && plain_jump (b_jump b).

Definition plain_function (f : func) : bool :=
  forallb plain_block (fn_blocks f).

Definition plain_module (md : module) : Prop :=
  forall f, In (IFunc f) md -> plain_function f = true.

(** ## The statement

    An IR configuration and a located configuration match when they
    are at the same point of the same function with the same memory,
    and the operands of the next step read the same values from the
    homes as from the IR's environment. The values of dead
    temporaries can differ. *)

(** The names the next step reads at a program point. The sources of
    phi nodes are read by the step that enters the block, which the
    simulation covers. *)
Definition next_uses (pt : point) : list name :=
  match pt with
  | Exec _ (i :: _) _ => Validate.inst_uses i
  | Exec _ [] j => Validate.jump_uses j
  | _ => []
  end.

Definition same_frame (fr : frame) (lf : lframe) : Prop :=
  fr_fn fr = lf_fn lf /\ fr_locals fr = lf_locals lf /\
  fr_doomed fr = lf_doomed lf /\ fr_at fr = lf_at lf.

Definition matches (lo : layout) (c : config) (l : lconfig) : Prop :=
  let lf := lc_frame l in
  let pm := lo_place lo (lf_fn lf) in
  same_frame (c_frame c) lf /\
  Forall2 (fun fp lp => same_frame (fst fp) (fst lp) /\ snd fp = snd lp)
          (c_callers c) (lc_callers l) /\
  c_mem c = lc_mem l /\ c_fuel c = lc_fuel l /\
  forall s0 n, loses (lost_before lo (lf_fn lf) (lf_at lf)) (lf_store lf) s0 ->
    In n (next_uses (lf_at lf)) ->
    lookup n (view pm s0) = lookup n (fr_env (c_frame c)).

(** A call of f with the arguments xs starts an IR run and a located
    run. The located run starts from any store that has the
    parameters in their homes. *)
Definition starts (lo : layout) (f : func) (xs : list word) (m : mem) (fuel : Z)
    (c0 : config) (l0 : lconfig) : Prop :=
  exists fr st,
    call_frame f xs = Some fr /\
    loaded (lo_place lo f) (fr_env fr) st /\
    c0 = mkConfig fr [] m fuel /\
    l0 = mkLConfig (placed fr st) [] m fuel.

(** The two runs match before their first step. The first step of a
    call enters a block or snapshots the arguments, and neither reads
    a temporary. *)
Lemma starts_match lo f xs m fuel c0 l0 :
  starts lo f xs m fuel c0 l0 -> matches lo c0 l0.
Proof.
  intros (fr & st & Frame & _ & -> & ->).
  split; [repeat split|]. split; [constructor|].
  split; [reflexivity|]. split; [reflexivity|].
  cbn. intros s0 n _ Used. exfalso.
  unfold call_frame in Frame.
  destruct (Nat.ltb _ _); [discriminate|].
  destruct (fn_blocks f); [discriminate|].
  injection Frame as <-. cbn in Used.
  destruct (variadic_func f); exact Used.
Qed.

(** The located run [refines] the IR run when every located
    configuration it reaches matches an IR configuration that the IR
    run reaches, and it can only stop with an outcome of that IR
    configuration. *)
Definition refines (ge : genv) (lo : layout) (c0 : config) (l0 : lconfig) : Prop :=
  forall l, lreachable ge lo l0 l ->
    exists c, reachable ge c0 c /\ matches lo c l /\
      forall o, lfinal ge lo l o -> final ge c o.

(** A layout is a sound allocation for a module when the located run
    of every call refines its IR run. *)
Definition allocation_sound (md : module) (lo : layout) : Prop :=
  forall ge f xs m fuel c0 l0,
    ge_module ge = md -> In (IFunc f) md ->
    starts lo f xs m fuel c0 l0 -> refines ge lo c0 l0.

(** A name has one home for the whole function. If fusion removes
    only its last definition, the located step still writes that home
    and can destroy another live value. We therefore count definitions
    before and after fusion. A name may disappear entirely or keep all
    its definitions, including repeated ones. Functions that fall back
    to ghost homes need no restriction. *)
Definition fully_materialized (md : module) : Prop :=
  forall f pl rc, In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc ->
    let emitted := materialized f (allocated_blocks pl) in
    forall n, In n emitted ->
      List.length (filter (name_eqb n) emitted) =
      List.length (filter (name_eqb n) (map fst (function_temps f))).

(** The ABI drops unused span tests and limits. Fusion also replaces
    a guarded renewal or a limit check by a full check that ignores
    the second operand. Other discarded operands are proofs, which
    have private ghost homes. Source locations read no temporaries.
    A later simulation can skip the reads of a dropped instruction
    once we prove that it always finishes without side effects. *)
Definition retained_reads (reads : nmap unit) (i : inst) : Prop :=
  match i with
  | Let d W (SpanTest _ _) [_] | Let d L (Limit _) [_] =>
      nm_mem d reads = false -> Validate.inst_uses i = []
  | Let _ A (RenewIf _ _ _ _) [_; Tmp _]
  | Let _ A (CheckLimit _ _ _ _) [_; Tmp _] => False
  | _ => True
  end.

Definition no_dropped_reads (md : module) : Prop :=
  forall f pl rc bs b i, In (IFunc f) md -> lower_function (module_symbols md) f = Some pl ->
    allocated_context (module_symbols md) f pl = Some rc ->
    Fuse.fused_blocks (fn_params f) (fn_blocks f) = Some bs ->
    In b (fn_blocks f) -> In i (b_insts b) -> retained_reads (auxiliary_reads bs) i.

(** The first allocation theorem covers plain functions whose
    definitions agree on storage and whose reads survive lowering. *)
Definition allocation_statement : Prop :=
  forall md, Validate.valid md = Some true -> plain_module md -> fully_materialized md ->
    no_dropped_reads md ->
    allocation_sound md (allocated_layout (module_symbols md)).

(** ## A layout with nothing to prove

    Give every temporary a ghost of its own and let no step lose a
    home. The located program is then the IR with its environment
    spelled as a store. This layout is the test that the located
    semantics is the IR's when placement plays no part. *)

Definition ghost_layout : layout :=
  mkLayout ghost_placement (fun _ _ => nothing) (fun _ _ => nothing)
           (fun _ => nothing) (fun _ => nothing).

Definition ghost_statement : Prop :=
  forall md, Validate.valid md = Some true -> allocation_sound md ghost_layout.
