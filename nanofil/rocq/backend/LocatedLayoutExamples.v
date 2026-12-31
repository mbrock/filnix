(** The allocator can remove a [[temporary]] when it folds a comparison
    into a branch or a [[flight]] into a load. We compare the homes that
    remain with the instructions that read and write them. *)

From Stdlib Require Import String List Bool ZArith.
From Nanofil Require Import Term Syntax Maps Values.
From Nanofil Require Validate IRNotation.
From Backend Require Import Asm Plan Layout Abi Regs Amd64Survives Amd64StaticUsesLines
  Located LocatedAllocation Amd64AllocatedHome Amd64AuditRegisters Amd64Machine Amd64PointerExamples.
From Backend Require Fuse LocatedAbi.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** The allocator checks registers across calls. The machine model also
    clobbers argument and result registers, but none of those registers
    can hold a temporary. *)
Lemma scratch_register r :
  (scratch_home (HReg r) <-> In (home_register r) caller_saved) /\
  (scratch_home (HReg r) <-> hreg_callee_saved r = false) /\
  forall s, regs (clobber_scratch s) (home_register r) =
    if hreg_callee_saved r then regs s (home_register r) else 3.
Proof.
  assert (Same : scratch_home (HReg r) <-> In r caller_saved_hregs).
  { split.
    - intros (r' & E & H). now injection E as ->.
    - intro H. now exists r. }
  rewrite Same. destruct r; cbn; intuition discriminate.
Qed.

(** The caller can lose a register while a callee runs. A back edge
    can lose the same register after it moves the arguments of the phi
    nodes. Neither event can overwrite a frame slot or a ghost. *)
Lemma loss_sets sy f i h :
  let lo := allocated_layout sy in
  let volatile := match h with HReg r => In (home_register r) caller_saved | _ => False end in
  (lo_before lo f i h <-> inst_call i = RCallDuringReads /\ volatile) /\
  (lo_during lo f i h <-> inst_call i <> RCallNone /\ volatile) /\
  (lo_poll lo f h <-> volatile) /\ (lo_return lo f h <-> volatile).
Proof.
  cbn. destruct h as [r|off|n low].
  - rewrite (proj1 (scratch_register r)). cbn. tauto.
  - assert (~ scratch_home (HSlot off)) by (intros (? & E & _); discriminate). tauto.
  - assert (~ scratch_home (HGhost n low)) by (intros (? & E & _); discriminate). tauto.
Qed.

(** Direct calls, getters and local initializers become lists of actions. Other plain instructions
    stay intact or disappear when nobody reads the result. In all
    three cases the layout predicts when the call can clobber a register. *)
Lemma direct_call sy payload reads i pi :
  plain_inst i = true -> Fuse.not_emitted i = false ->
  lower_inst sy payload reads (FPlain i) = Some pi ->
  (pi = PInst (FPlain i) \/ pi = PAbi [] \/ LocatedAbi.preserves (FPlain i) pi) /\
  inst_call i = pinst_call pi.
Proof.
  destruct i as [d k o args| | | |r callee args| | | | | |]; intros Plain Emit Lower;
    try discriminate; try (injection Lower as <-; split; [left|]; reflexivity).
  all: try solve [injection Lower as <-; split; [right; right; split; [reflexivity|split; [reflexivity|apply incl_refl]]|reflexivity]].
  2: { destruct callee; try discriminate. pose proof (LocatedAbi.direct_preserves _ _ _ _ _ _ _ Lower) as H.
       split; [right; right; exact H|exact (proj1 (proj2 H))]. }
  cbn in Plain. apply andb_true_iff in Plain as [Args Op].
  destruct k; destruct o; try discriminate;
    try (injection Lower as <-; split; [left|]; reflexivity).
  all: destruct args as [|x [|y xs]]; try (injection Lower as <-; split; [left|]; reflexivity).
  all: destruct x; try discriminate; try (injection Lower as <-; split; [left|]; reflexivity).
  all: try solve [injection Lower as <-; split; [right; right; split; [reflexivity|split; [reflexivity|apply incl_refl || apply incl_nil_l]]|reflexivity]].
  all: try solve [destruct y, xs; injection Lower as <-;
    (split; [left|]; reflexivity) ||
    (split; [right; right; split; [reflexivity|split; [reflexivity|apply incl_refl]]|reflexivity])].
  all: cbn in Lower; destruct (nm_mem d reads); try discriminate;
    injection Lower as <-; split; auto.
Qed.

(** A check and its first access share a plan instruction. The access
    determines when a helper can run, just as it does for a later access
    that reuses the same proof. *)
Lemma access_calls st i q p a c :
  Fuse.proven_access st i q p = Some a ->
  inst_call i = pinst_call (PInst (FFused c a)) /\
  inst_call i = pinst_call (PInst (FReused a)).
Proof.
  destruct i as [d k o args| | | | | | | | | |]; cbn; try discriminate.
  all: try (destruct o; try discriminate).
  all: intro E; repeat match type of E with
    | context [if ?b then _ else _] => destruct b
    | context [match ?x with _ => _ end] => is_var x; destruct x
    end; try discriminate; injection E as <-; split; reflexivity.
Qed.

Lemma numbered_calls tm eis :
  map ri_call (einsts_to_r_acc tm eis []) = map einst_call eis.
Proof.
  enough (forall acc, map ri_call (einsts_to_r_acc tm eis acc) =
                      rev (map ri_call acc) ++ map einst_call eis) by apply (H []).
  induction eis as [|ei eis IH]; intro acc; cbn.
  - unfold rev'. rewrite <- rev_alt, app_nil_r, map_rev. reflexivity.
  - rewrite IH. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Import IRNotation.

Definition pressure :=
  ir_fn{ "export" "pressure"(L %"a", L %"b", L %"c", L %"d", L %"e", L %"f", L %"g", L %"h") -> (RClass L) {
    @"entry":
      %"x" : L = Add %"a", %"b";
      %"y" : L = Add %"c", %"d";
      %"z" : L = Add %"e", %"f";
      %"w" : L = Add %"g", %"h";
      %"u" : L = Add %"x", %"y";
      %"v" : L = Add %"z", %"w";
      %"s" : L = Add %"u", %"v" => ret %"s"
  } }.

Definition countdown :=
  ir_fn{ "export" "countdown"(L %"n") -> (RClass L) {
    @"entry": => goto "loop";
    @"loop" [%"i" : L = phi("entry" => %"n", "loop" => %"next")]:
      %"next" : L = Sub %"i", #1;
      %"more" : W = (Cmp Ne L) %"next", #0
      => br %"more" ? poll "loop" : "exit";
    @"exit": => ret %"next"
  } }.

Definition fresh :=
  ir_fn{ "export" "fresh"(L %"n") -> (RClass P) {
    @"entry": %"p" : P = (Alloc 8) %"n";
      %"d" = %"p" +p %"n" => ret %"d"
  } }.

Definition pointers es :=
  ir_fn{ "export" "pointers"(P %"p") -> (RClass P) {
    @"entry": %"d" = %"p" +p #8;
      %"q" : A = (Check 0 8 Read 8) %"d";
      %"x" : P = (RawLoadPointer 0 es) %"q";
      %"r" : A = (Check 0 8 Write 8) %"p";
      (RawStorePointer 0 (Tmp (TAtom "x")) (Tmp (TAtom "r")) Validate.store_effects)
      => ret %"d"
  } }.

Definition scalar :=
  ir_fn{ "export" "scalar"(P %"p") -> (RClass L) {
    @"entry": %"d" = %"p" +p #8;
      %"q" : A = (Check 0 8 Read 8) %"d";
      %"x" : L = (RawLoad LdL 0) %"q";
      %"r" : A = (Check 0 16 Write 8) %"p";
      store Wl [%"r" + 0] <- %"x";
      %"y" : L = (RawLoad LdL 8) %"r" => ret %"y"
  } }.

(** The validator rejects the next three functions because each defines
    c twice. Running layout directly keeps the first definition and folds
    the second into a branch or a store. Each needs b after that fold. *)
Definition collision :=
  ir_fn{ "export" "collision"(L %"a") -> (RClass L) {
    @"entry": %"c" : W = Copy #2;
      %"b" : L = Copy #42;
      %"c" : W = (Cmp Ne L) %"a", #0 => br %"c" ? "yes" : "no";
    @"yes": => ret %"b";
    @"no": => ret #1
  } }.

Definition sum_branch :=
  ir_fn{ "export" "sum_branch"(L %"a") -> (RClass L) {
    @"entry": %"c" : L = Copy #2;
      %"b" : L = Copy #42;
      %"c" : L = Add %"a", #1;
      %"flag" : W = (Cmp Ne L) %"c", #0 => br %"flag" ? "yes" : "no";
    @"yes": => ret %"b";
    @"no": => ret #1
  } }.

Definition flight_mix :=
  ir_fn{ "export" "flight_mix"(P %"a", P %"p") -> (RClass L) {
    @"entry": %"c" = %"a" +p #0;
      %"b" : L = Copy #42;
      %"c" = %"p" +p #8;
      %"q" : A = (Check 0 8 Write 8) %"c";
      store Wl [%"q" + 0] <- %"b" => ret %"b"
  } }.

Definition homes f :=
  let pm := function_placement (module_symbols [IFunc f]) f in
  map (fun '(n,k) => (n, pm_home pm n, match k with P => Some (pm_lower pm n) | _ => None end))
      (pm_temps pm).

Definition listing f :=
  match module_code_allocated [IFunc f] with
  | piece :: _ => match piece tt with Some [ls] => ls | _ => [] end
  | _ => []
  end.

(** We start at the first incoming argument and stop at the first return.
    We keep calls and instructions that mention an allocatable register
    or one of the frame offsets under test. This omits the bounds tests
    that use only scratch registers. *)
Definition mentions offsets (o : operand) :=
  let allocated r := existsb (fun h => existsb (String.eqb r)
    [hreg64 h; hreg32 h; hreg16 h; hreg8 h]) all_hregs in
  match o with
  | OReg r => allocated r
  | OMem (LInt d) "rbp" => existsb (Z.eqb (-d)) offsets
  | OMem _ b => allocated b
  | OMemIndex _ b i | OMemScale _ b i _ => allocated b || allocated i
  | _ => false
  end.

Fixpoint trace_lines offsets started (ls : list line) : list string :=
  match ls with
  | [] | Ins "ret" _ _ :: _ => []
  | Ins op suffix os :: rest =>
      let active := started || match os with OReg "rdx" :: _ => true | _ => false end in
      let tail := trace_lines offsets active rest in
      if active && (String.eqb op "call" || existsb (mentions offsets) os)
      then String.concat "" (op :: (match suffix with Some s => s | None => "" end)
                              :: operands_parts os []) :: tail
      else tail
  | _ :: rest => trace_lines offsets started rest
  end.

Definition trace f offsets := trace_lines offsets false (listing f).

Definition calls f :=
  let sy := module_symbols [IFunc f] in
  match lower_function sy f with
  | Some pl =>
      let '(tm,_,_,_) := number_func_blocks (fn_blocks f)
        (number_params (body_params f) (nm_empty, ZMap.empty class, [], O)) in
      Some (map pinst_call (flat_map pb_insts (pl_blocks pl)),
            map ri_call (einsts_to_r_acc tm (flat_map eb_insts (allocated_blocks pl)) []))
  | None => None
  end.

Example validated_plain :
  forallb (fun f => plain_function f &&
    match Validate.valid [IFunc f] with Some true => true | _ => false end)
    [pressure; countdown; fresh; pointers load_effects; pointers Validate.atomic_load_effects;
     scalar] = true /\
  forallb (fun f => plain_function f &&
    match Validate.valid [IFunc f] with Some false => true | _ => false end)
    [collision; sum_branch; flight_mix] = true.
Proof. vm_compute. split; reflexivity. Qed.

(** The plan has no separate instruction for either check. Charging a
    call to the check would move the loss before the raw access. *)
Example fused_call_timing :
  let f := pointers Validate.atomic_load_effects in
  map inst_call (flat_map b_insts (fn_blocks f)) =
    [RCallNone; RCallNone; RCallAfterReads; RCallNone; RCallDuringReads] /\
  calls f = Some ([RCallNone; RCallAfterReads; RCallDuringReads],
                  [RCallNone; RCallAfterReads; RCallDuringReads]).
Proof. vm_compute. repeat split. Qed.

(** A flight can take its capability from a different operand than
    its address. Both the plain function test and the validator reject
    this global source, for which the emitter has no implementation. *)
Example global_lower :
  let f := ir_fn{ "export" "badlower"(L %"a") -> (RClass P) {
    @"entry": (Flight (TAtom "d") Copy [FValue (Tmp (TAtom "a"))]
                        (LowerOf (Global (TAtom "g")))) => ret %"d"
  } } in
  plain_function f = false /\ Validate.valid [IFunc f] = Some false /\
  existsb (fun l => match l with
                    | Ins "todo" None [OSym (ELit (LSym "lower of a global"))] => true
                    | _ => false end) (listing f) = true.
Proof. vm_compute. repeat split. Qed.

Definition in_reg n r := (TAtom n, HReg r, @None home).
Definition rooted n r off := (TAtom n, HReg r, Some (HSlot off)).
Definition erased n := (TAtom n, HGhost (TAtom n) false, @None home).

(** The eighth argument arrives on the stack. The fourth addition
    reads it back from the spill slot below the frame pointer. *)
Example spill_homes :
  homes pressure =
    [in_reg "a" HR10; in_reg "b" HR11; in_reg "c" HRbx; in_reg "d" HR12;
     in_reg "e" HR13; in_reg "f" HR14; in_reg "g" HR15; (TAtom "h", HSlot 8, None);
     in_reg "x" HR10; in_reg "y" HR11; in_reg "z" HRbx; in_reg "w" HR12;
     in_reg "u" HR10; in_reg "v" HR11; in_reg "s" HR10] /\
  calls pressure = Some (repeat RCallNone 7, repeat RCallNone 7) /\
  trace pressure [8; -40] =
    ["movq %rdx, %r10"; "movq %rcx, %r11"; "movq %r8, %rbx"; "movq %r9, %r12";
     "movq 16(%rbp), %r13"; "movq 24(%rbp), %r14"; "movq 32(%rbp), %r15";
     "movq 40(%rbp), %rax"; "movq %rax, -8(%rbp)";
     "addq %r11, %r10"; "leaq (%rbx,%r12), %r11"; "leaq (%r13,%r14), %rbx";
     "movq %r15, %r12"; "addq -8(%rbp), %r12"; "addq %r11, %r10";
     "leaq (%rbx,%r12), %r11"; "addq %r11, %r10"; "movq %r10, %rdx";
     "movq -32(%rbp), %rbx"; "movq -40(%rbp), %r12"; "movq -48(%rbp), %r13";
     "movq -56(%rbp), %r14"; "movq -64(%rbp), %r15"].
Proof. vm_compute. repeat split. Qed.

(** The [[phi]] moves the next count into the saved register before
    the [[poll]]. The exit path skips both the move and the call. *)
Example poll_homes :
  homes countdown = [in_reg "n" HRbx; in_reg "i" HRbx; in_reg "next" HR10; erased "more"] /\
  calls countdown = Some ([RCallNone; RCallNone], [RCallNone]) /\
  polls_into countdown (TAtom "loop") (TAtom "loop") = true /\
  trace countdown [] =
    ["movq %rdx, %rbx"; "leaq -1(%rbx), %r10"; "cmpq $0, %r10"; "movq %r10, %rbx";
     "call filc_pollcheck_slow@PLT"; "movq %r10, %rdx"; "movq -32(%rbp), %rbx"].
Proof. vm_compute. repeat split. Qed.

Example allocation_homes :
  homes fresh = [in_reg "n" HRbx; rooted "p" HR10 40; rooted "d" HR10 32] /\
  calls fresh = Some ([RCallAfterReads; RCallNone], [RCallAfterReads; RCallNone]) /\
  trace fresh [40;32] =
    ["movq %rdx, %rbx"; "movq %rbx, %rsi"; "call filc_allocate@PLT";
     "movq %rax, %r10"; "movq %rcx, -40(%rbp)"; "movq -40(%rbp), %rcx";
     "movq %rcx, -32(%rbp)"; "addq %rbx, %r10"; "movq %r10, %rdx";
     "movq -32(%rbp), %rcx"; "movq -24(%rbp), %rbx"].
Proof. vm_compute. repeat split. Qed.

(** The original pointer and its offset remain live together. They
    share a [[lower]], while the loaded pointer needs a separate root.
    The store reloads both pointers after its last helper call. *)
Example pointer_homes (atomic : bool) :
  let f := pointers (if atomic then Validate.atomic_load_effects else load_effects) in
  let kinds := [RCallNone; if atomic then RCallAfterReads else RCallNone; RCallDuringReads] in
  shared_flights f = [(TAtom "d", TAtom "p")] /\
  homes f = [rooted "p" HRbx 64; rooted "d" HR12 64; erased "q";
             rooted "x" HR13 48; erased "r"] /\
  calls f = Some (kinds, kinds) /\
  trace f [48;64] =
    ["movq %rdx, %rbx"; "movq %rcx, -64(%rbp)"; "leaq 8(%rbx), %r12";
     "movq %r12, %rax"; "movq -64(%rbp), %rcx"] ++
    (if atomic then ["call filc_load_ptr_atomic_with_manual_tracking_outline@PLT"] else []) ++
    ["movq %rax, %r13"; "movq %rcx, -48(%rbp)"; "movq %rbx, %rax"; "movq -64(%rbp), %rcx";
     "call filc_object_ensure_aux_ptr_outline@PLT"; "movq -48(%rbp), %rsi";
     "call filc_store_barrier_for_lower_slow@PLT"; "movq %rbx, %rax"; "movq -64(%rbp), %rcx";
     "movq -48(%rbp), %rsi"; "movq %r13, %r9"; "movq %r12, %rdx"; "movq -64(%rbp), %rcx";
     "movq -24(%rbp), %rbx"; "movq -32(%rbp), %r12"; "movq -40(%rbp), %r13"].
Proof. destruct atomic; vm_compute; repeat split. Qed.

Example flight_reuse :
  homes scalar = [rooted "p" HR10 40; (TAtom "d", HGhost (TAtom "d") false,
                  Some (HGhost (TAtom "d") true)); erased "q"; in_reg "x" HR11;
                  erased "r"; in_reg "y" HR10] /\
  calls scalar = Some (repeat RCallNone 4, repeat RCallNone 3) /\
  match lower_function (module_symbols [IFunc scalar]) scalar with
  | Some pl => match flat_map eb_insts (allocated_blocks pl) with
    | [EFlightFused _ _ _ _ _ _ _ _; EPlain _ (PInst (FFused _ _));
       EPlain _ (PInst (FReused (ALoad _ _ _ 8 _)))] => True
    | _ => False end
  | None => False end /\
  trace scalar [40] =
    ["movq %rdx, %r10"; "movq %rcx, -40(%rbp)"; "leaq 8(%r10), %rax";
     "movq -40(%rbp), %rcx"; "movq (%rax), %r11"; "movq %r10, %rax";
     "movq -40(%rbp), %rcx"; "movq %r11, (%rax)"; "leaq 8(%r10), %rax";
     "movq (%rax), %r10"; "movq %r10, %rdx"].
Proof. vm_compute. repeat split. Qed.

(** The comparison sets flags without changing the register that holds
    42. The located step instead writes its Boolean result into that
    register. No store can then give both names their required values. *)
Example comparison_collision :
  homes collision = [in_reg "a" HR11; in_reg "c" HR10; in_reg "b" HR10; in_reg "c" HR10] /\
  trace collision [] = ["movq %rdx, %r11"; "movl $2, %r10d"; "movl $42, %r10d";
                        "cmpq $0, %r11"; "movq %r10, %rdx"].
Proof. vm_compute. repeat split. Qed.

Lemma incompatible_reads st :
  let pm := function_placement (module_symbols [IFunc collision]) collision in
  read_temp pm st (TAtom "c") W = Some (WInt 1) ->
  read_temp pm st (TAtom "b") L <> Some (WInt 42).
Proof. vm_compute. destruct (st (HReg HR10)); discriminate. Qed.

Example sum_collision :
  homes sum_branch = [in_reg "a" HR11; in_reg "c" HR10; in_reg "b" HR10;
                      in_reg "c" HR10; erased "flag"] /\
  trace sum_branch [] = ["movq %rdx, %r11"; "movl $2, %r10d"; "movl $42, %r10d";
                         "leaq 1(%r11), %rax"; "movq %r10, %rdx"].
Proof. vm_compute. repeat split. Qed.

(** The second flight reads the lower of p directly. The old slot of c
    still holds the lower of a, which can name a different object. *)
Example flight_collision :
  shared_flights flight_mix = [] /\
  homes flight_mix = [rooted "a" HR10 40; rooted "p" HR11 32; rooted "c" HR10 24;
                      in_reg "b" HR10; rooted "c" HR10 24; erased "q"] /\
  trace flight_mix [24;32;40] =
    ["movq %rdx, %r10"; "movq %rcx, -40(%rbp)"; "movq %r8, %r11";
     "movq %r9, -32(%rbp)"; "movq -40(%rbp), %rcx"; "movq %rcx, -24(%rbp)";
     "movl $42, %r10d"; "leaq 8(%r11), %rax"; "movq -32(%rbp), %rcx";
     "movq %r10, (%rax)"; "movq %r10, %rdx"].
Proof. vm_compute. repeat split. Qed.
